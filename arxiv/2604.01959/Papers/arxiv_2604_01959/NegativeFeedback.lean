module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev and Anton V.
   Proskurnikov, "Output Corridor Impulsive Control of First-order Continuous System with
   Non-local Attractivity Analysis", arXiv:2604.01959v1 (2026-04-02),
   https://arxiv.org/abs/2604.01959v1. Copyright (c) 2026 Alexander Medvedev and Anton V.
   Proskurnikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01959.OneCycle

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Tightened Ultimate Bounds and Uniqueness under Negative Feedback

Analysis of the scalar impulsive feedback system $\dot{x}(t) = a x(t)$ ($a < 0$) in the negative
feedback regime where the frequency modulation function $\Phi : \mathbb{R} \to \mathbb{R}$ is
non-decreasing on $[0, \infty)$ and the amplitude modulation function
$F : \mathbb{R} \to \mathbb{R}$ is non-increasing on $[0, \infty)$.

## Main declarations

* `ImpulsiveCorridor.auxPsi`: auxiliary map
  $\Psi(x) = \frac{F(x) \mathrm{e}^{a \Phi(x)}}{1 - \mathrm{e}^{a \Phi(x)}}$, its algebraic
  difference-quotient representation (`ImpulsiveCorridor.auxPsi_eq_sub_div`), convex-combination
  representation of `returnMap` (`ImpulsiveCorridor.returnMap_eq_convex_auxPsi`), fixed-point
  equivalence (`ImpulsiveCorridor.fixedPt_returnMap_iff_fixedPt_auxPsi`), positivity, range
  bounds, antitonicity (`ImpulsiveCorridor.antitoneOn_auxPsi`), monotonicity of $\Psi \circ \Psi$
  (`ImpulsiveCorridor.monotoneOn_auxPsi_comp`), continuity
  (`ImpulsiveCorridor.continuousOn_auxPsi`), and compactness and nonemptiness of the nonnegative
  fixed-point set of $\Psi \circ \Psi$ (`ImpulsiveCorridor.isCompact_fixedPts_auxPsi_sq`,
  `ImpulsiveCorridor.nonempty_fixedPts_auxPsi_sq`).
* `ImpulsiveCorridor.lowerBoundSeq`, `ImpulsiveCorridor.upperBoundSeq`,
  `ImpulsiveCorridor.minPsiTwoFixedPt`, `ImpulsiveCorridor.maxPsiTwoFixedPt`: iterative bounding
  sequences $m_n = (\Psi \circ \Psi)^n(0)$ and $M_n = (\Psi \circ \Psi)^n(\Psi(0)) = \Psi(m_n)$
  together with their guarded supremum and infimum limits $m_*$ and $M_*$, monotonicity,
  non-strict and strict comparison bounds (`ImpulsiveCorridor.lowerBoundSeq_le_upperBoundSeq`,
  `ImpulsiveCorridor.lowerBoundSeq_lt_upperBoundSeq_of_strictAntiOn`), constant-modulation
  equality witness (`ImpulsiveCorridor.upperBoundSeq_one_eq_lowerBoundSeq_one_const`,
  `ImpulsiveCorridor.not_lowerBoundSeq_one_lt_upperBoundSeq_one_const`,
  `ImpulsiveCorridor.exists_negativeFeedback_not_lowerBoundSeq_lt_upperBoundSeq`), mutual
  $\Psi$-duality (`ImpulsiveCorridor.auxPsi_minPsiTwoFixedPt`,
  `ImpulsiveCorridor.auxPsi_maxPsiTwoFixedPt`), and least/greatest fixed-point characterizations
  (`ImpulsiveCorridor.isLeast_minPsiTwoFixedPt`,
  `ImpulsiveCorridor.isGreatest_maxPsiTwoFixedPt`).
* `ImpulsiveCorridor.mapsTo_returnMap_Icc_boundSeq`,
  `ImpulsiveCorridor.mapsTo_returnMap_Icc_minMaxPsiTwo`,
  `ImpulsiveCorridor.minPsiTwoFixedPt_le_liminf_preStateSeq`,
  `ImpulsiveCorridor.limsup_preStateSeq_le_maxPsiTwoFixedPt`,
  `ImpulsiveCorridor.tightened_ultimate_bounds_closedLoopSol`,
  `ImpulsiveCorridor.IsImpulsiveFeedbackSolution.tightened_ultimate_bounds`: forward invariance of
  $[m_n, M_n]$ and $[m_*, M_*]$, global discrete attraction of $[m_*, M_*]$, and tightened
  continuous-time ultimate bounds
  $m_* \le \liminf_{t \to \infty} x(t) \le \limsup_{t \to \infty} x(t) \le
  \mathrm{e}^{-a \Phi(M_*)} M_*$.
* `ImpulsiveCorridor.fixedPt_mem_Icc_minMaxPsiTwo`,
  `ImpulsiveCorridor.tendsto_preStateSeq_of_minPsiTwo_eq_maxPsiTwo`,
  `ImpulsiveCorridor.liminf_limsup_closedLoopSol_of_minPsiTwo_eq_maxPsiTwo`,
  `ImpulsiveCorridor.periodicPt_mem_Icc_minMaxPsiTwo`: inclusion of fixed points and discrete
  periodic orbits in $[m_*, M_*]$, and global convergence to the $1$-cycle when $m_* = M_*$.
* `ImpulsiveCorridor.hasDerivAt_returnMap`,
  `ImpulsiveCorridor.deriv_returnMap_le_exp_of_negativeFeedback`,
  `ImpulsiveCorridor.ae_deriv_returnMap_le_exp`,
  `ImpulsiveCorridor.ae_abs_deriv_returnMap_le_max_of_neg_le`,
  `ImpulsiveCorridor.strictMonoOn_sub_returnMap`,
  `ImpulsiveCorridor.existsUnique_nonneg_fixedPt_of_negativeFeedback`: derivative formula and
  almost-everywhere upper bound $Q'(x) \le \mathrm{e}^{a \Phi_1} < 1$, one-sided contraction
  upgrade, strict monotonicity of $x \mapsto x - Q(x)$ on $[0, \infty)$, and uniqueness of the
  nonnegative fixed point of $Q$.

## Source correspondence

* `root.tex`, Section V (`\label{sec.negative}`, lines 347–507):
  - Auxiliary map $\Psi$ and compact solution set of `\eqref{eq:psi2}` (lines 355–380):
    `auxPsi`, `auxPsi_eq_sub_div`, `auxPsi_pos`, `auxPsi_mem_Icc`, `antitoneOn_auxPsi`,
    `monotoneOn_auxPsi_comp`, `continuousOn_auxPsi`, `isCompact_fixedPts_auxPsi_sq`,
    `nonempty_fixedPts_auxPsi_sq`.
  - Convex-combination identity `\eqref{eq:Q-bound}` (line 433) and fixed-point equivalence
    (line 466): `returnMap_eq_convex_auxPsi`, `fixedPt_returnMap_iff_fixedPt_auxPsi`.
  - Lemma 2 (`\label{lem.bound}`, `\eqref{eq:bounds_new}`, lines 386–463): `lowerBoundSeq`,
    `upperBoundSeq`, `minPsiTwoFixedPt`, `maxPsiTwoFixedPt`,
    `upperBoundSeq_eq_auxPsi_lowerBoundSeq`, `monotone_lowerBoundSeq`, `antitone_upperBoundSeq`,
    `lowerBoundSeq_zero_lt_upperBoundSeq_zero`, `lowerBoundSeq_le_upperBoundSeq`,
    `lowerBoundSeq_lt_upperBoundSeq_of_strictAntiOn`, `tendsto_lowerBoundSeq`,
    `tendsto_upperBoundSeq`, `minPsiTwoFixedPt_pos`, `minPsiTwoFixedPt_le_maxPsiTwoFixedPt`,
    `auxPsi_minPsiTwoFixedPt`, `auxPsi_maxPsiTwoFixedPt`, `isLeast_minPsiTwoFixedPt`,
    `isGreatest_maxPsiTwoFixedPt`, `mapsTo_returnMap_Icc_boundSeq`,
    `mapsTo_returnMap_Icc_minMaxPsiTwo`, `minPsiTwoFixedPt_le_liminf_preStateSeq`,
    `limsup_preStateSeq_le_maxPsiTwoFixedPt`, `tightened_ultimate_bounds_closedLoopSol`,
    `IsImpulsiveFeedbackSolution.tightened_ultimate_bounds`.
  - Corollary 1 and periodic orbit inclusion (lines 468–473): `fixedPt_mem_Icc_minMaxPsiTwo`,
    `tendsto_preStateSeq_of_minPsiTwo_eq_maxPsiTwo`,
    `liminf_limsup_closedLoopSol_of_minPsiTwo_eq_maxPsiTwo`,
    `periodicPt_mem_Icc_minMaxPsiTwo`.
  - Derivative bound `\eqref{eq:less1}`, Proposition 6 (`\label{prop.id-Q}`), and one-sided
    global contraction simplification (lines 486–506): `hasDerivAt_returnMap`,
    `deriv_returnMap_le_exp_of_negativeFeedback`, `ae_deriv_returnMap_le_exp`,
    `ae_abs_deriv_returnMap_le_max_of_neg_le`, `strictMonoOn_sub_returnMap`,
    `existsUnique_nonneg_fixedPt_of_negativeFeedback`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2604_01959.ImpulsiveCorridor

/-! ### 1. Auxiliary map $\Psi$, convex-combination identity, and compact fixed-point set -/

/-- Auxiliary negative-feedback map
$\Psi(x) = \frac{F(x) \mathrm{e}^{a \Phi(x)}}{1 - \mathrm{e}^{a \Phi(x)}}$ associated with the
discrete return map $Q(x) = \mathrm{e}^{a \Phi(x)} (x + F(x))$. -/
noncomputable def auxPsi (a : ℝ) (Φ F : ℝ → ℝ) (x : ℝ) : ℝ :=
  F x * Real.exp (a * Φ x) / (1 - Real.exp (a * Φ x))

/-- Definitional unfolding of `auxPsi`. -/
theorem auxPsi_def (a : ℝ) (Φ F : ℝ → ℝ) (x : ℝ) :
    auxPsi a Φ F x = F x * Real.exp (a * Φ x) / (1 - Real.exp (a * Φ x)) :=
  (rfl)

/-- Pointwise identification $\Psi(x) = \mathrm{oneCycleFixedPt}\; a\; (\Phi(x))\; (F(x))$. -/
theorem auxPsi_eq_oneCycleFixedPt (a : ℝ) (Φ F : ℝ → ℝ) (x : ℝ) :
    auxPsi a Φ F x = oneCycleFixedPt a (Φ x) (F x) := by
  rw [auxPsi_def, oneCycleFixedPt_def]

/-- Algebraic difference-quotient identity
$\Psi(x) = \frac{Q(x) - \mathrm{e}^{a \Phi(x)} x}{1 - \mathrm{e}^{a \Phi(x)}}$. -/
theorem auxPsi_eq_sub_div (a : ℝ) (Φ F : ℝ → ℝ) (x : ℝ) :
    auxPsi a Φ F x =
      (returnMap a Φ F x - Real.exp (a * Φ x) * x) / (1 - Real.exp (a * Φ x)) := by
  rw [auxPsi_def, returnMap_def]
  congr 1
  ring

/-- Convex-combination decomposition
$Q(x) = \mathrm{e}^{a \Phi(x)} x + (1 - \mathrm{e}^{a \Phi(x)}) \Psi(x)$ of `returnMap` when
$a < 0$ and $\Phi(x) > 0$. -/
theorem returnMap_eq_convex_auxPsi {a : ℝ} {Φ F : ℝ → ℝ} {x : ℝ}
    (ha : a < 0) (hΦ : 0 < Φ x) :
    returnMap a Φ F x =
      Real.exp (a * Φ x) * x + (1 - Real.exp (a * Φ x)) * auxPsi a Φ F x := by
  have hden : 1 - Real.exp (a * Φ x) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ))).ne'
  rw [returnMap_def, auxPsi_def, mul_div_cancel₀ _ hden]
  ring

/-- Convex-combination sandwich bounds placing `returnMap a Φ F x` between $x$ and
`auxPsi a Φ F x` when $a < 0$ and $\Phi(x) > 0$. -/
theorem min_le_returnMap_and_returnMap_le_max {a : ℝ} {Φ F : ℝ → ℝ} {x : ℝ}
    (ha : a < 0) (hΦ : 0 < Φ x) :
    min x (auxPsi a Φ F x) ≤ returnMap a Φ F x ∧
      returnMap a Φ F x ≤ max x (auxPsi a Φ F x) := by
  have hr_pos : 0 < Real.exp (a * Φ x) := Real.exp_pos _
  have h1r_pos : 0 < 1 - Real.exp (a * Φ x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ))
  rw [returnMap_eq_convex_auxPsi ha hΦ]
  refine ⟨?_, ?_⟩
  · have h1 : Real.exp (a * Φ x) * min x (auxPsi a Φ F x) ≤ Real.exp (a * Φ x) * x :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hr_pos.le
    have h2 : (1 - Real.exp (a * Φ x)) * min x (auxPsi a Φ F x) ≤
        (1 - Real.exp (a * Φ x)) * auxPsi a Φ F x :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) h1r_pos.le
    linarith
  · have h1 : Real.exp (a * Φ x) * x ≤ Real.exp (a * Φ x) * max x (auxPsi a Φ F x) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hr_pos.le
    have h2 : (1 - Real.exp (a * Φ x)) * auxPsi a Φ F x ≤
        (1 - Real.exp (a * Φ x)) * max x (auxPsi a Φ F x) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) h1r_pos.le
    linarith

/-- For $a < 0$ and $\Phi(x) > 0$, $x$ is a fixed point of `returnMap` if and only if $x$ is a
fixed point of `auxPsi`. -/
theorem fixedPt_returnMap_iff_fixedPt_auxPsi {a : ℝ} {Φ F : ℝ → ℝ} {x : ℝ}
    (ha : a < 0) (hΦ : 0 < Φ x) :
    returnMap a Φ F x = x ↔ auxPsi a Φ F x = x := by
  have h1r_pos : 0 < 1 - Real.exp (a * Φ x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ))
  rw [returnMap_eq_convex_auxPsi ha hΦ]
  constructor
  · intro h
    have hmul : (1 - Real.exp (a * Φ x)) * (auxPsi a Φ F x - x) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hzero | hsub
    · linarith
    · linarith
  · intro h
    rw [h]
    ring

/-- Strict positivity of `auxPsi a Φ F x` when $a < 0$, $\Phi(x) > 0$, and $F(x) > 0$. -/
theorem auxPsi_pos {a : ℝ} {Φ F : ℝ → ℝ} {x : ℝ}
    (ha : a < 0) (hΦ : 0 < Φ x) (hF : 0 < F x) :
    0 < auxPsi a Φ F x := by
  rw [auxPsi_eq_oneCycleFixedPt]
  exact oneCycleFixedPt_pos ha hΦ hF

/-- Nonnegativity of `auxPsi a Φ F x` when $a < 0$, $\Phi(x) > 0$, and $F(x) \ge 0$. -/
theorem auxPsi_nonneg {a : ℝ} {Φ F : ℝ → ℝ} {x : ℝ}
    (ha : a < 0) (hΦ : 0 < Φ x) (hF : 0 ≤ F x) :
    0 ≤ auxPsi a Φ F x := by
  rw [auxPsi_def]
  have h1r_pos : 0 < 1 - Real.exp (a * Φ x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ))
  exact div_nonneg (mul_nonneg hF (Real.exp_pos _).le) h1r_pos.le

/-- Global range enclosure
$\Psi(x) \in \left[\frac{F_1 \mathrm{e}^{a \Phi_2}}{1 - \mathrm{e}^{a \Phi_2}},
\frac{F_2 \mathrm{e}^{a \Phi_1}}{1 - \mathrm{e}^{a \Phi_1}}\right]$ for all $x \ge 0$ under global
modulation bounds $\Phi(x) \in [\Phi_1, \Phi_2]$ ($\Phi_1 > 0$) and $F(x) \in [F_1, F_2]$
($F_1 > 0$) with $a < 0$. -/
theorem auxPsi_mem_Icc {a Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) {x : ℝ} (hx : 0 ≤ x) :
    auxPsi a Φ F x ∈ Set.Icc
      (F₁ * Real.exp (a * Φ₂) / (1 - Real.exp (a * Φ₂)))
      (F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))) := by
  have hΦx := hΦ x hx
  have hFx := hF x hx
  have hΦx_pos : 0 < Φ x := lt_of_lt_of_le hΦ₁ hΦx.1
  have hΦ₂_pos : 0 < Φ₂ := lt_of_lt_of_le hΦx_pos hΦx.2
  have h1r₁ : 0 < 1 - Real.exp (a * Φ₁) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₁))
  have h1rx : 0 < 1 - Real.exp (a * Φ x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦx_pos))
  have h1r₂ : 0 < 1 - Real.exp (a * Φ₂) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₂_pos))
  have hexp_lo : Real.exp (a * Φ₂) ≤ Real.exp (a * Φ x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hΦx.2 ha.le)
  have hexp_hi : Real.exp (a * Φ x) ≤ Real.exp (a * Φ₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hΦx.1 ha.le)
  have hFx_nonneg : 0 ≤ F x := hF₁.le.trans hFx.1
  have hF₂_nonneg : 0 ≤ F₂ := hFx_nonneg.trans hFx.2
  rw [auxPsi_def]
  refine ⟨?_, ?_⟩
  · exact div_le_div₀ (mul_nonneg hFx_nonneg (Real.exp_pos _).le)
      (mul_le_mul hFx.1 hexp_lo (Real.exp_pos _).le hFx_nonneg)
      h1rx (by linarith)
  · exact div_le_div₀ (mul_nonneg hF₂_nonneg (Real.exp_pos _).le)
      (mul_le_mul hFx.2 hexp_hi (Real.exp_pos _).le hF₂_nonneg)
      h1r₁ (by linarith)

/-- Under negative feedback ($\Phi$ non-decreasing and $F$ non-increasing on $[0, \infty)$) with
$a < 0$, $\Phi > 0$, and $F \ge 0$ on $[0, \infty)$, `auxPsi a Φ F` is antitone on $[0, \infty)$. -/
theorem antitoneOn_auxPsi {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ_pos : ∀ x ≥ 0, 0 < Φ x) (hF_nonneg : ∀ x ≥ 0, 0 ≤ F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    AntitoneOn (auxPsi a Φ F) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [auxPsi_def, auxPsi_def]
  have hΦx_pos : 0 < Φ x := hΦ_pos x hx
  have h1rx : 0 < 1 - Real.exp (a * Φ x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦx_pos))
  have hexp_le : Real.exp (a * Φ y) ≤ Real.exp (a * Φ x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hΦ_mono hx hy hxy) ha.le)
  have hF_le : F y ≤ F x := hF_anti hx hy hxy
  have hFx_nonneg : 0 ≤ F x := hF_nonneg x hx
  exact div_le_div₀ (mul_nonneg hFx_nonneg (Real.exp_pos _).le)
    (mul_le_mul hF_le hexp_le (Real.exp_pos _).le hFx_nonneg)
    h1rx (by linarith)

/-- Under negative feedback with $a < 0$, $\Phi > 0$, and $F \ge 0$ on $[0, \infty)$, the
two-fold composition $\Psi \circ \Psi$ is monotone on $[0, \infty)$. -/
theorem monotoneOn_auxPsi_comp {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ_pos : ∀ x ≥ 0, 0 < Φ x) (hF_nonneg : ∀ x ≥ 0, 0 ≤ F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    MonotoneOn (auxPsi a Φ F ∘ auxPsi a Φ F) (Set.Ici 0) := by
  have hanti := antitoneOn_auxPsi ha hΦ_pos hF_nonneg hΦ_mono hF_anti
  intro x hx y hy hxy
  have hΨx : auxPsi a Φ F x ∈ Set.Ici 0 := auxPsi_nonneg ha (hΦ_pos x hx) (hF_nonneg x hx)
  have hΨy : auxPsi a Φ F y ∈ Set.Ici 0 := auxPsi_nonneg ha (hΦ_pos y hy) (hF_nonneg y hy)
  exact hanti hΨy hΨx (hanti hx hy hxy)

/-- If $\Phi$ and $F$ are continuous on $[0, \infty)$ with $a < 0$ and $\Phi > 0$ on $[0, \infty)$,
then `auxPsi a Φ F` is continuous on $[0, \infty)$. -/
theorem continuousOn_auxPsi {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ_pos : ∀ x ≥ 0, 0 < Φ x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0)) :
    ContinuousOn (auxPsi a Φ F) (Set.Ici 0) := by
  have hfun : auxPsi a Φ F = fun x ↦ F x * Real.exp (a * Φ x) / (1 - Real.exp (a * Φ x)) :=
    funext (auxPsi_def a Φ F)
  rw [hfun]
  have hexp : ContinuousOn (fun x ↦ Real.exp (a * Φ x)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hΦ_cont)
  refine (hF_cont.mul hexp).div (continuousOn_const.sub hexp) fun x hx ↦ ?_
  exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha (hΦ_pos x hx)))).ne'

/-- Under global modulation bounds $\Phi(x) \in [\Phi_1, \Phi_2]$ ($\Phi_1 > 0$) and
$F(x) \in [F_1, F_2]$ ($F_1 > 0$) with $a < 0$ and continuous $\Phi, F$ on $[0, \infty)$, the set
of nonnegative solutions to $x = \Psi(\Psi(x))$ is compact. -/
theorem isCompact_fixedPts_auxPsi_sq {a Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0)) :
    IsCompact {x : ℝ | 0 ≤ x ∧ auxPsi a Φ F (auxPsi a Φ F x) = x} := by
  set lo := F₁ * Real.exp (a * Φ₂) / (1 - Real.exp (a * Φ₂))
  set hi := F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx).1
  have hF_pos : ∀ x ≥ 0, 0 < F x := fun x hx ↦ lt_of_lt_of_le hF₁ (hF x hx).1
  have hΨ_cont : ContinuousOn (auxPsi a Φ F) (Set.Ici 0) :=
    continuousOn_auxPsi ha hΦ_pos hΦ_cont hF_cont
  have hmaps : Set.MapsTo (auxPsi a Φ F) (Set.Ici 0) (Set.Ici 0) :=
    fun x hx ↦ (auxPsi_pos ha (hΦ_pos x hx) (hF_pos x hx)).le
  have hsq_cont : ContinuousOn (fun x ↦ auxPsi a Φ F (auxPsi a Φ F x) - x) (Set.Ici 0) :=
    (hΨ_cont.comp hΨ_cont hmaps).sub continuousOn_id
  have hclosed : IsClosed {x : ℝ | 0 ≤ x ∧ auxPsi a Φ F (auxPsi a Φ F x) = x} := by
    have heq_set : {x : ℝ | 0 ≤ x ∧ auxPsi a Φ F (auxPsi a Φ F x) = x} =
        Set.Ici 0 ∩ (fun x ↦ auxPsi a Φ F (auxPsi a Φ F x) - x) ⁻¹' {0} := by
      ext x
      simp [sub_eq_zero]
    rw [heq_set]
    exact hsq_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hsub : {x : ℝ | 0 ≤ x ∧ auxPsi a Φ F (auxPsi a Φ F x) = x} ⊆ Set.Icc lo hi := by
    rintro x ⟨hx, hfp⟩
    rw [← hfp]
    exact auxPsi_mem_Icc ha hΦ₁ hΦ hF₁ hF (hmaps hx)
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

/-- Under global modulation bounds $\Phi(x) \in [\Phi_1, \Phi_2]$ ($\Phi_1 > 0$) and
$F(x) \in [F_1, F_2]$ ($F_1 > 0$) with $a < 0$ and continuous $\Phi, F$ on $[0, \infty)$, the set
of nonnegative solutions to $x = \Psi(\Psi(x))$ is nonempty (and consists of strictly positive
states). -/
theorem nonempty_fixedPts_auxPsi_sq {a Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0)) :
    {x : ℝ | 0 ≤ x ∧ auxPsi a Φ F (auxPsi a Φ F x) = x}.Nonempty := by
  obtain ⟨xStar, -, hx_pos, hfp⟩ := exists_pos_fixedPt_returnMap ha hΦ₁ hΦ hF₁ hF hΦ_cont hF_cont
  have hΦx : 0 < Φ xStar := lt_of_lt_of_le hΦ₁ (hΦ xStar hx_pos.le).1
  have hΨ : auxPsi a Φ F xStar = xStar :=
    (fixedPt_returnMap_iff_fixedPt_auxPsi ha hΦx).mp hfp
  refine ⟨xStar, hx_pos.le, ?_⟩
  rw [hΨ, hΨ]

/-! ### 2. Iterative sequences $m_n, M_n$, limits $m_*, M_*$, and tightened bounds -/

/-- Lower bounding sequence $m_n = (\Psi \circ \Psi)^n(0)$ for the negative-feedback system. -/
noncomputable def lowerBoundSeq (a : ℝ) (Φ F : ℝ → ℝ) (n : ℕ) : ℝ :=
  (fun x ↦ auxPsi a Φ F (auxPsi a Φ F x))^[n] 0

/-- Definitional unfolding of `lowerBoundSeq`. -/
theorem lowerBoundSeq_def (a : ℝ) (Φ F : ℝ → ℝ) (n : ℕ) :
    lowerBoundSeq a Φ F n = (fun x ↦ auxPsi a Φ F (auxPsi a Φ F x))^[n] 0 :=
  (rfl)

@[simp, grind =]
theorem lowerBoundSeq_zero (a : ℝ) (Φ F : ℝ → ℝ) :
    lowerBoundSeq a Φ F 0 = 0 :=
  (rfl)

@[simp, grind =]
theorem lowerBoundSeq_succ (a : ℝ) (Φ F : ℝ → ℝ) (n : ℕ) :
    lowerBoundSeq a Φ F (n + 1) =
      auxPsi a Φ F (auxPsi a Φ F (lowerBoundSeq a Φ F n)) :=
  Function.iterate_succ_apply' (fun x ↦ auxPsi a Φ F (auxPsi a Φ F x)) n 0

/-- Upper bounding sequence $M_n = (\Psi \circ \Psi)^n(\Psi(0))$ for the negative-feedback
system. -/
noncomputable def upperBoundSeq (a : ℝ) (Φ F : ℝ → ℝ) (n : ℕ) : ℝ :=
  (fun x ↦ auxPsi a Φ F (auxPsi a Φ F x))^[n] (auxPsi a Φ F 0)

/-- Definitional unfolding of `upperBoundSeq`. -/
theorem upperBoundSeq_def (a : ℝ) (Φ F : ℝ → ℝ) (n : ℕ) :
    upperBoundSeq a Φ F n =
      (fun x ↦ auxPsi a Φ F (auxPsi a Φ F x))^[n] (auxPsi a Φ F 0) :=
  (rfl)

@[simp, grind =]
theorem upperBoundSeq_zero (a : ℝ) (Φ F : ℝ → ℝ) :
    upperBoundSeq a Φ F 0 = auxPsi a Φ F 0 :=
  (rfl)

@[simp, grind =]
theorem upperBoundSeq_succ (a : ℝ) (Φ F : ℝ → ℝ) (n : ℕ) :
    upperBoundSeq a Φ F (n + 1) =
      auxPsi a Φ F (auxPsi a Φ F (upperBoundSeq a Φ F n)) :=
  Function.iterate_succ_apply' (fun x ↦ auxPsi a Φ F (auxPsi a Φ F x)) n (auxPsi a Φ F 0)

/-- Exact duality $M_n = \Psi(m_n)$ relating the upper and lower iterative sequences at every
step $n$. -/
theorem upperBoundSeq_eq_auxPsi_lowerBoundSeq (a : ℝ) (Φ F : ℝ → ℝ) :
    ∀ n : ℕ, upperBoundSeq a Φ F n = auxPsi a Φ F (lowerBoundSeq a Φ F n)
  | 0 => rfl
  | n + 1 => by
      rw [upperBoundSeq_succ, upperBoundSeq_eq_auxPsi_lowerBoundSeq a Φ F n, lowerBoundSeq_succ]

/-- Companion duality $m_{n+1} = \Psi(M_n)$ expressing the $(n+1)$-th lower iterate in terms of
the $n$-th upper iterate. -/
theorem lowerBoundSeq_succ_eq_auxPsi_upperBoundSeq (a : ℝ) (Φ F : ℝ → ℝ) (n : ℕ) :
    lowerBoundSeq a Φ F (n + 1) = auxPsi a Φ F (upperBoundSeq a Φ F n) := by
  rw [lowerBoundSeq_succ, upperBoundSeq_eq_auxPsi_lowerBoundSeq]

/-- Minimal nonnegative fixed point $m_* = \sup_{n \in \mathbb{N}} m_n$ of $\Psi \circ \Psi$. -/
noncomputable def minPsiTwoFixedPt (a : ℝ) (Φ F : ℝ → ℝ) : ℝ :=
  ⨆ n : ℕ, lowerBoundSeq a Φ F n

/-- Definitional unfolding of `minPsiTwoFixedPt`. -/
theorem minPsiTwoFixedPt_def (a : ℝ) (Φ F : ℝ → ℝ) :
    minPsiTwoFixedPt a Φ F = ⨆ n : ℕ, lowerBoundSeq a Φ F n :=
  (rfl)

/-- Maximal nonnegative fixed point $M_* = \inf_{n \in \mathbb{N}} M_n$ of $\Psi \circ \Psi$. -/
noncomputable def maxPsiTwoFixedPt (a : ℝ) (Φ F : ℝ → ℝ) : ℝ :=
  ⨅ n : ℕ, upperBoundSeq a Φ F n

/-- Definitional unfolding of `maxPsiTwoFixedPt`. -/
theorem maxPsiTwoFixedPt_def (a : ℝ) (Φ F : ℝ → ℝ) :
    maxPsiTwoFixedPt a Φ F = ⨅ n : ℕ, upperBoundSeq a Φ F n :=
  (rfl)

/-- Under $a < 0$, $\Phi > 0$, and $F > 0$ on $[0, \infty)$, every iterate `lowerBoundSeq a Φ F n`
is nonnegative. -/
theorem lowerBoundSeq_nonneg {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) :
    ∀ n : ℕ, 0 ≤ lowerBoundSeq a Φ F n
  | 0 => le_rfl
  | n + 1 => by
      rw [lowerBoundSeq_succ]
      have hn := lowerBoundSeq_nonneg ha hΦ hF n
      have h1 := (auxPsi_pos ha (hΦ _ hn) (hF _ hn)).le
      exact (auxPsi_pos ha (hΦ _ h1) (hF _ h1)).le

/-- Under $a < 0$, $\Phi > 0$, and $F > 0$ on $[0, \infty)$, every post-initial iterate
`lowerBoundSeq a Φ F (n + 1)` is strictly positive. -/
theorem lowerBoundSeq_succ_pos {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) (n : ℕ) :
    0 < lowerBoundSeq a Φ F (n + 1) := by
  rw [lowerBoundSeq_succ]
  have hn := lowerBoundSeq_nonneg ha hΦ hF n
  have h1 := (auxPsi_pos ha (hΦ _ hn) (hF _ hn)).le
  exact auxPsi_pos ha (hΦ _ h1) (hF _ h1)

/-- Under $a < 0$, $\Phi > 0$, and $F > 0$ on $[0, \infty)$, every iterate `upperBoundSeq a Φ F n`
is strictly positive. -/
theorem upperBoundSeq_pos {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) (n : ℕ) :
    0 < upperBoundSeq a Φ F n := by
  rw [upperBoundSeq_eq_auxPsi_lowerBoundSeq]
  have hn := lowerBoundSeq_nonneg ha hΦ hF n
  exact auxPsi_pos ha (hΦ _ hn) (hF _ hn)

/-- Initial strict separation $m_0 = 0 < \Psi(0) = M_0$ when $a < 0$, $\Phi(0) > 0$, and
$F(0) > 0$. -/
theorem lowerBoundSeq_zero_lt_upperBoundSeq_zero {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₀ : 0 < Φ 0) (hF₀ : 0 < F 0) :
    lowerBoundSeq a Φ F 0 < upperBoundSeq a Φ F 0 := by
  rw [lowerBoundSeq_zero, upperBoundSeq_zero]
  exact auxPsi_pos ha hΦ₀ hF₀

/-- Under negative feedback with $a < 0$, $\Phi > 0$, and $F > 0$ on $[0, \infty)$, the sequence
`lowerBoundSeq a Φ F` is monotone non-decreasing. -/
theorem monotone_lowerBoundSeq {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    Monotone (lowerBoundSeq a Φ F) := by
  have hcomp := monotoneOn_auxPsi_comp ha hΦ (fun x hx ↦ (hF x hx).le) hΦ_mono hF_anti
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero =>
    rw [lowerBoundSeq_zero]
    exact (lowerBoundSeq_succ_pos ha hΦ hF 0).le
  | succ n ih =>
    have hstep := hcomp (lowerBoundSeq_nonneg ha hΦ hF n)
      (lowerBoundSeq_nonneg ha hΦ hF (n + 1)) ih
    simpa only [Function.comp_apply, ← lowerBoundSeq_succ] using hstep

/-- Under negative feedback with $a < 0$, $\Phi > 0$, and $F > 0$ on $[0, \infty)$, the sequence
`upperBoundSeq a Φ F` is antitone non-increasing. -/
theorem antitone_upperBoundSeq {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    Antitone (upperBoundSeq a Φ F) := by
  have hanti := antitoneOn_auxPsi ha hΦ (fun x hx ↦ (hF x hx).le) hΦ_mono hF_anti
  have hmono := monotone_lowerBoundSeq ha hΦ hF hΦ_mono hF_anti
  intro k l hkl
  rw [upperBoundSeq_eq_auxPsi_lowerBoundSeq, upperBoundSeq_eq_auxPsi_lowerBoundSeq]
  exact hanti (lowerBoundSeq_nonneg ha hΦ hF k) (lowerBoundSeq_nonneg ha hΦ hF l) (hmono hkl)

/-- Non-strict comparison $m_n \le M_n$ for all $n \in \mathbb{N}$ under negative feedback with
$a < 0$, $\Phi > 0$, and $F > 0$ on $[0, \infty)$. -/
theorem lowerBoundSeq_le_upperBoundSeq {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    ∀ n : ℕ, lowerBoundSeq a Φ F n ≤ upperBoundSeq a Φ F n := by
  have hcomp := monotoneOn_auxPsi_comp ha hΦ (fun x hx ↦ (hF x hx).le) hΦ_mono hF_anti
  intro n
  induction n with
  | zero =>
    exact (lowerBoundSeq_zero_lt_upperBoundSeq_zero ha (hΦ 0 le_rfl) (hF 0 le_rfl)).le
  | succ n ih =>
    rw [lowerBoundSeq_succ, upperBoundSeq_succ]
    exact hcomp (lowerBoundSeq_nonneg ha hΦ hF n) (upperBoundSeq_pos ha hΦ hF n).le ih

/-- If `auxPsi a Φ F` is strictly antitone on $[0, \infty)$ with $a < 0$, $\Phi > 0$, and
$F > 0$ on $[0, \infty)$, then `lowerBoundSeq a Φ F` is strictly increasing,
`upperBoundSeq a Φ F` is strictly decreasing, and $m_n < M_n$ holds strictly for all
$n \in \mathbb{N}$. -/
theorem lowerBoundSeq_lt_upperBoundSeq_of_strictAntiOn {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hstrict : StrictAntiOn (auxPsi a Φ F) (Set.Ici 0)) :
    StrictMono (lowerBoundSeq a Φ F) ∧
      StrictAnti (upperBoundSeq a Φ F) ∧
      ∀ n : ℕ, lowerBoundSeq a Φ F n < upperBoundSeq a Φ F n := by
  have hcomp : StrictMonoOn (auxPsi a Φ F ∘ auxPsi a Φ F) (Set.Ici 0) := by
    intro x hx y hy hxy
    have hΨx : auxPsi a Φ F x ∈ Set.Ici 0 := (auxPsi_pos ha (hΦ x hx) (hF x hx)).le
    have hΨy : auxPsi a Φ F y ∈ Set.Ici 0 := (auxPsi_pos ha (hΦ y hy) (hF y hy)).le
    exact hstrict hΨy hΨx (hstrict hx hy hxy)
  have hmono : StrictMono (lowerBoundSeq a Φ F) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    induction n with
    | zero =>
      rw [lowerBoundSeq_zero]
      exact lowerBoundSeq_succ_pos ha hΦ hF 0
    | succ n ih =>
      have hstep := hcomp (lowerBoundSeq_nonneg ha hΦ hF n)
        (lowerBoundSeq_nonneg ha hΦ hF (n + 1)) ih
      simpa only [Function.comp_apply, ← lowerBoundSeq_succ] using hstep
  have hanti : StrictAnti (upperBoundSeq a Φ F) := by
    intro k l hkl
    rw [upperBoundSeq_eq_auxPsi_lowerBoundSeq, upperBoundSeq_eq_auxPsi_lowerBoundSeq]
    exact hstrict (lowerBoundSeq_nonneg ha hΦ hF k) (lowerBoundSeq_nonneg ha hΦ hF l) (hmono hkl)
  refine ⟨hmono, hanti, fun n ↦ ?_⟩
  induction n with
  | zero =>
    exact lowerBoundSeq_zero_lt_upperBoundSeq_zero ha (hΦ 0 le_rfl) (hF 0 le_rfl)
  | succ n ih =>
    rw [lowerBoundSeq_succ, upperBoundSeq_succ]
    exact hcomp (lowerBoundSeq_nonneg ha hΦ hF n) (upperBoundSeq_pos ha hΦ hF n).le ih

/-- For constant modulation functions $\Phi \equiv \Phi_1$ and $F \equiv F_1$, the first iterates
of the upper and lower bounding sequences coincide: $M_1 = m_1$. -/
theorem upperBoundSeq_one_eq_lowerBoundSeq_one_const (a Φ₁ F₁ : ℝ) :
    upperBoundSeq a (fun _ ↦ Φ₁) (fun _ ↦ F₁) 1 =
      lowerBoundSeq a (fun _ ↦ Φ₁) (fun _ ↦ F₁) 1 := by
  simp [auxPsi_def]

/-- For constant modulation functions $\Phi \equiv \Phi_1$ and $F \equiv F_1$, the strict
inequality $m_1 < M_1$ does not hold. -/
theorem not_lowerBoundSeq_one_lt_upperBoundSeq_one_const (a Φ₁ F₁ : ℝ) :
    ¬ lowerBoundSeq a (fun _ ↦ Φ₁) (fun _ ↦ F₁) 1 <
      upperBoundSeq a (fun _ ↦ Φ₁) (fun _ ↦ F₁) 1 := by
  rw [upperBoundSeq_one_eq_lowerBoundSeq_one_const]
  exact lt_irrefl _

/-- Non-degenerate constant-modulation witness: for any $a < 0$, $\Phi_1 > 0$, and $F_1 > 0$, the
constant modulation functions $\Phi \equiv \Phi_1$ and $F \equiv F_1$ satisfy all standing
positivity, interval, local Lipschitz, and monotonicity hypotheses on $[0, \infty)$ with
$m_1 > 0$, while refuting $\forall n,\; m_n < M_n$. -/
theorem exists_negativeFeedback_not_lowerBoundSeq_lt_upperBoundSeq {a Φ₁ F₁ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hF₁ : 0 < F₁) :
    ∃ Φ F : ℝ → ℝ,
      (∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₁) ∧
      (∀ x ≥ 0, F x ∈ Set.Icc F₁ F₁) ∧
      LocallyLipschitzOn (Set.Ici 0) Φ ∧
      LocallyLipschitzOn (Set.Ici 0) F ∧
      MonotoneOn Φ (Set.Ici 0) ∧
      AntitoneOn F (Set.Ici 0) ∧
      0 < lowerBoundSeq a Φ F 1 ∧
      ¬ ∀ n : ℕ, lowerBoundSeq a Φ F n < upperBoundSeq a Φ F n := by
  refine ⟨fun _ ↦ Φ₁, fun _ ↦ F₁,
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ _ ↦ ⟨0, Set.univ, Filter.univ_mem, (LipschitzWith.const Φ₁).lipschitzOnWith⟩,
    fun _ _ ↦ ⟨0, Set.univ, Filter.univ_mem, (LipschitzWith.const F₁).lipschitzOnWith⟩,
    fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl,
    lowerBoundSeq_succ_pos ha (fun _ _ ↦ hΦ₁) (fun _ _ ↦ hF₁) 0,
    fun hall ↦ not_lowerBoundSeq_one_lt_upperBoundSeq_one_const a Φ₁ F₁ (hall 1)⟩

/-- Upper boundedness guard for the range of `lowerBoundSeq` under negative feedback. -/
theorem bddAbove_range_lowerBoundSeq {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    BddAbove (Set.range (lowerBoundSeq a Φ F)) := by
  refine ⟨upperBoundSeq a Φ F 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (lowerBoundSeq_le_upperBoundSeq ha hΦ hF hΦ_mono hF_anti n).trans
    (antitone_upperBoundSeq ha hΦ hF hΦ_mono hF_anti (Nat.zero_le n))

/-- Lower boundedness guard for the range of `upperBoundSeq` when $a < 0$, $\Phi > 0$, and
$F > 0$ on $[0, \infty)$. -/
theorem bddBelow_range_upperBoundSeq {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) :
    BddBelow (Set.range (upperBoundSeq a Φ F)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (upperBoundSeq_pos ha hΦ hF n).le

/-- Every term $m_n$ is bounded above by `minPsiTwoFixedPt a Φ F`. -/
theorem lowerBoundSeq_le_minPsiTwoFixedPt {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) (n : ℕ) :
    lowerBoundSeq a Φ F n ≤ minPsiTwoFixedPt a Φ F := by
  rw [minPsiTwoFixedPt_def]
  exact le_ciSup (bddAbove_range_lowerBoundSeq ha hΦ hF hΦ_mono hF_anti) n

/-- Every term $M_n$ bounds `maxPsiTwoFixedPt a Φ F` from above. -/
theorem maxPsiTwoFixedPt_le_upperBoundSeq {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) (n : ℕ) :
    maxPsiTwoFixedPt a Φ F ≤ upperBoundSeq a Φ F n := by
  rw [maxPsiTwoFixedPt_def]
  exact ciInf_le (bddBelow_range_upperBoundSeq ha hΦ hF) n

/-- Under negative feedback, `lowerBoundSeq a Φ F` converges to `minPsiTwoFixedPt a Φ F` as
$n \to \infty$. -/
theorem tendsto_lowerBoundSeq {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    Tendsto (lowerBoundSeq a Φ F) atTop (𝓝 (minPsiTwoFixedPt a Φ F)) := by
  rw [minPsiTwoFixedPt_def]
  exact tendsto_atTop_ciSup
    (monotone_lowerBoundSeq ha hΦ hF hΦ_mono hF_anti)
    (bddAbove_range_lowerBoundSeq ha hΦ hF hΦ_mono hF_anti)

/-- Under negative feedback, `upperBoundSeq a Φ F` converges to `maxPsiTwoFixedPt a Φ F` as
$n \to \infty$. -/
theorem tendsto_upperBoundSeq {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    Tendsto (upperBoundSeq a Φ F) atTop (𝓝 (maxPsiTwoFixedPt a Φ F)) := by
  rw [maxPsiTwoFixedPt_def]
  exact tendsto_atTop_ciInf
    (antitone_upperBoundSeq ha hΦ hF hΦ_mono hF_anti)
    (bddBelow_range_upperBoundSeq ha hΦ hF)

/-- Strict positivity $0 < m_*$ of `minPsiTwoFixedPt` under negative feedback. -/
theorem minPsiTwoFixedPt_pos {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    0 < minPsiTwoFixedPt a Φ F :=
  (lowerBoundSeq_succ_pos ha hΦ hF 0).trans_le
    (lowerBoundSeq_le_minPsiTwoFixedPt ha hΦ hF hΦ_mono hF_anti 1)

/-- Ordering $m_* \le M_*$ between the minimal and maximal limits under negative feedback. -/
theorem minPsiTwoFixedPt_le_maxPsiTwoFixedPt {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    minPsiTwoFixedPt a Φ F ≤ maxPsiTwoFixedPt a Φ F := by
  rw [minPsiTwoFixedPt_def, maxPsiTwoFixedPt_def]
  refine ciSup_le fun k ↦ le_ciInf fun n ↦ ?_
  calc
    lowerBoundSeq a Φ F k ≤ lowerBoundSeq a Φ F (max k n) :=
      monotone_lowerBoundSeq ha hΦ hF hΦ_mono hF_anti (le_max_left k n)
    _ ≤ upperBoundSeq a Φ F (max k n) :=
      lowerBoundSeq_le_upperBoundSeq ha hΦ hF hΦ_mono hF_anti (max k n)
    _ ≤ upperBoundSeq a Φ F n :=
      antitone_upperBoundSeq ha hΦ hF hΦ_mono hF_anti (le_max_right k n)

/-- Mutual duality $\Psi(m_*) = M_*$ under continuous negative feedback on $[0, \infty)$. -/
theorem auxPsi_minPsiTwoFixedPt {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    auxPsi a Φ F (minPsiTwoFixedPt a Φ F) = maxPsiTwoFixedPt a Φ F := by
  have hm_pos := minPsiTwoFixedPt_pos ha hΦ hF hΦ_mono hF_anti
  have hΨ_cont := continuousOn_auxPsi ha hΦ hΦ_cont hF_cont
  have htend_Ψ : Tendsto (fun n ↦ auxPsi a Φ F (lowerBoundSeq a Φ F n)) atTop
      (𝓝 (auxPsi a Φ F (minPsiTwoFixedPt a Φ F))) :=
    (hΨ_cont.continuousAt (Ici_mem_nhds hm_pos)).tendsto.comp
      (tendsto_lowerBoundSeq ha hΦ hF hΦ_mono hF_anti)
  have heq : (fun n ↦ auxPsi a Φ F (lowerBoundSeq a Φ F n)) = upperBoundSeq a Φ F :=
    funext fun n ↦ (upperBoundSeq_eq_auxPsi_lowerBoundSeq a Φ F n).symm
  rw [heq] at htend_Ψ
  exact tendsto_nhds_unique htend_Ψ (tendsto_upperBoundSeq ha hΦ hF hΦ_mono hF_anti)

/-- Mutual duality $\Psi(M_*) = m_*$ under continuous negative feedback on $[0, \infty)$. -/
theorem auxPsi_maxPsiTwoFixedPt {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    auxPsi a Φ F (maxPsiTwoFixedPt a Φ F) = minPsiTwoFixedPt a Φ F := by
  have hM_pos : 0 < maxPsiTwoFixedPt a Φ F :=
    (minPsiTwoFixedPt_pos ha hΦ hF hΦ_mono hF_anti).trans_le
      (minPsiTwoFixedPt_le_maxPsiTwoFixedPt ha hΦ hF hΦ_mono hF_anti)
  have hΨ_cont := continuousOn_auxPsi ha hΦ hΦ_cont hF_cont
  have htend_Ψ : Tendsto (fun n ↦ auxPsi a Φ F (upperBoundSeq a Φ F n)) atTop
      (𝓝 (auxPsi a Φ F (maxPsiTwoFixedPt a Φ F))) :=
    (hΨ_cont.continuousAt (Ici_mem_nhds hM_pos)).tendsto.comp
      (tendsto_upperBoundSeq ha hΦ hF hΦ_mono hF_anti)
  have heq : (fun n ↦ auxPsi a Φ F (upperBoundSeq a Φ F n)) =
      fun n ↦ lowerBoundSeq a Φ F (n + 1) :=
    funext fun n ↦ (lowerBoundSeq_succ_eq_auxPsi_upperBoundSeq a Φ F n).symm
  rw [heq] at htend_Ψ
  have htend_shift :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_lowerBoundSeq ha hΦ hF hΦ_mono hF_anti)
  exact tendsto_nhds_unique htend_Ψ htend_shift

/-- Sandwich helper: if $0 \le u \le v$ satisfy $v \le \Psi(u)$ and $\Psi(v) \le u$, then
$m_* \le u$ and $v \le M_*$. -/
private lemma minMaxPsiTwo_bounds_of_auxPsi_sandwich {a u v : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (hu : 0 ≤ u) (huv : u ≤ v) (hvΨu : v ≤ auxPsi a Φ F u) (hΨvu : auxPsi a Φ F v ≤ u) :
    minPsiTwoFixedPt a Φ F ≤ u ∧ v ≤ maxPsiTwoFixedPt a Φ F := by
  have hv : 0 ≤ v := hu.trans huv
  have hanti := antitoneOn_auxPsi ha hΦ (fun x hx ↦ (hF x hx).le) hΦ_mono hF_anti
  have hcomp := monotoneOn_auxPsi_comp ha hΦ (fun x hx ↦ (hF x hx).le) hΦ_mono hF_anti
  have hΨu_nonneg : 0 ≤ auxPsi a Φ F u := (auxPsi_pos ha (hΦ u hu) (hF u hu)).le
  have hΨv_nonneg : 0 ≤ auxPsi a Φ F v := (auxPsi_pos ha (hΦ v hv) (hF v hv)).le
  have hGu : auxPsi a Φ F (auxPsi a Φ F u) ≤ u :=
    (hanti hv hΨu_nonneg hvΨu).trans hΨvu
  have hGv : v ≤ auxPsi a Φ F (auxPsi a Φ F v) :=
    hvΨu.trans (hanti hΨv_nonneg hu hΨvu)
  have hv_M0 : v ≤ upperBoundSeq a Φ F 0 := by
    rw [upperBoundSeq_zero]
    exact hvΨu.trans (hanti le_rfl hu hu)
  have hm_le : ∀ n : ℕ, lowerBoundSeq a Φ F n ≤ u := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih =>
      rw [lowerBoundSeq_succ]
      exact (hcomp (lowerBoundSeq_nonneg ha hΦ hF n) hu ih).trans hGu
  have hM_ge : ∀ n : ℕ, v ≤ upperBoundSeq a Φ F n := by
    intro n
    induction n with
    | zero => exact hv_M0
    | succ n ih =>
      rw [upperBoundSeq_succ]
      exact hGv.trans (hcomp hv (upperBoundSeq_pos ha hΦ hF n).le ih)
  rw [minPsiTwoFixedPt_def, maxPsiTwoFixedPt_def]
  exact ⟨ciSup_le hm_le, le_ciInf hM_ge⟩

/-- Under continuous negative feedback on $[0, \infty)$, `minPsiTwoFixedPt a Φ F` is the least
nonnegative solution to $x = \Psi(\Psi(x))$. -/
theorem isLeast_minPsiTwoFixedPt {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    IsLeast {x : ℝ | 0 ≤ x ∧ auxPsi a Φ F (auxPsi a Φ F x) = x}
      (minPsiTwoFixedPt a Φ F) := by
  refine ⟨⟨(minPsiTwoFixedPt_pos ha hΦ hF hΦ_mono hF_anti).le, ?_⟩, ?_⟩
  · rw [auxPsi_minPsiTwoFixedPt ha hΦ hF hΦ_cont hF_cont hΦ_mono hF_anti,
      auxPsi_maxPsiTwoFixedPt ha hΦ hF hΦ_cont hF_cont hΦ_mono hF_anti]
  · rintro x ⟨hx, hfp⟩
    have hcomp := monotoneOn_auxPsi_comp ha hΦ (fun x hx' ↦ (hF x hx').le) hΦ_mono hF_anti
    have hm_le : ∀ n : ℕ, lowerBoundSeq a Φ F n ≤ x := by
      intro n
      induction n with
      | zero => exact hx
      | succ n ih =>
        rw [lowerBoundSeq_succ, ← hfp]
        exact hcomp (lowerBoundSeq_nonneg ha hΦ hF n) hx ih
    rw [minPsiTwoFixedPt_def]
    exact ciSup_le hm_le

/-- Under continuous negative feedback on $[0, \infty)$, `maxPsiTwoFixedPt a Φ F` is the greatest
nonnegative solution to $x = \Psi(\Psi(x))$. -/
theorem isGreatest_maxPsiTwoFixedPt {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ auxPsi a Φ F (auxPsi a Φ F x) = x}
      (maxPsiTwoFixedPt a Φ F) := by
  have hM_nonneg : 0 ≤ maxPsiTwoFixedPt a Φ F :=
    ((minPsiTwoFixedPt_pos ha hΦ hF hΦ_mono hF_anti).trans_le
      (minPsiTwoFixedPt_le_maxPsiTwoFixedPt ha hΦ hF hΦ_mono hF_anti)).le
  refine ⟨⟨hM_nonneg, ?_⟩, ?_⟩
  · rw [auxPsi_maxPsiTwoFixedPt ha hΦ hF hΦ_cont hF_cont hΦ_mono hF_anti,
      auxPsi_minPsiTwoFixedPt ha hΦ hF hΦ_cont hF_cont hΦ_mono hF_anti]
  · rintro x ⟨hx, hfp⟩
    have hanti := antitoneOn_auxPsi ha hΦ (fun x hx' ↦ (hF x hx').le) hΦ_mono hF_anti
    have hcomp := monotoneOn_auxPsi_comp ha hΦ (fun x hx' ↦ (hF x hx').le) hΦ_mono hF_anti
    have hΨx : 0 ≤ auxPsi a Φ F x := (auxPsi_pos ha (hΦ x hx) (hF x hx)).le
    have hx_M0 : x ≤ upperBoundSeq a Φ F 0 := by
      rw [← hfp, upperBoundSeq_zero]
      exact hanti le_rfl hΨx hΨx
    have hM_ge : ∀ n : ℕ, x ≤ upperBoundSeq a Φ F n := by
      intro n
      induction n with
      | zero => exact hx_M0
      | succ n ih =>
        rw [upperBoundSeq_succ, ← hfp]
        exact hcomp hx (upperBoundSeq_pos ha hΦ hF n).le ih
    rw [maxPsiTwoFixedPt_def]
    exact le_ciInf hM_ge

/-- Forward invariance of every iterative interval $[m_n, M_n]$ under `returnMap` in the negative
feedback regime. -/
theorem mapsTo_returnMap_Icc_boundSeq {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) (n : ℕ) :
    Set.MapsTo (returnMap a Φ F)
      (Set.Icc (lowerBoundSeq a Φ F n) (upperBoundSeq a Φ F n))
      (Set.Icc (lowerBoundSeq a Φ F n) (upperBoundSeq a Φ F n)) := by
  have hanti := antitoneOn_auxPsi ha hΦ (fun x hx ↦ (hF x hx).le) hΦ_mono hF_anti
  have hmono := monotone_lowerBoundSeq ha hΦ hF hΦ_mono hF_anti
  intro x hx
  have hmn_nonneg := lowerBoundSeq_nonneg ha hΦ hF n
  have hx_nonneg : 0 ≤ x := hmn_nonneg.trans hx.1
  have hMn_nonneg : 0 ≤ upperBoundSeq a Φ F n := hx_nonneg.trans hx.2
  have hΨ_lo : lowerBoundSeq a Φ F n ≤ auxPsi a Φ F x := by
    calc
      lowerBoundSeq a Φ F n ≤ lowerBoundSeq a Φ F (n + 1) := hmono (Nat.le_succ n)
      _ = auxPsi a Φ F (upperBoundSeq a Φ F n) :=
        lowerBoundSeq_succ_eq_auxPsi_upperBoundSeq a Φ F n
      _ ≤ auxPsi a Φ F x := hanti hx_nonneg hMn_nonneg hx.2
  have hΨ_hi : auxPsi a Φ F x ≤ upperBoundSeq a Φ F n := by
    rw [upperBoundSeq_eq_auxPsi_lowerBoundSeq]
    exact hanti hmn_nonneg hx_nonneg hx.1
  have hconv := min_le_returnMap_and_returnMap_le_max (F := F) ha (hΦ x hx_nonneg)
  exact ⟨(le_min hx.1 hΨ_lo).trans hconv.1, hconv.2.trans (max_le hx.2 hΨ_hi)⟩

/-- Forward invariance of the limiting attractor interval $[m_*, M_*]$ under `returnMap` in the
negative feedback regime. -/
theorem mapsTo_returnMap_Icc_minMaxPsiTwo {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    Set.MapsTo (returnMap a Φ F)
      (Set.Icc (minPsiTwoFixedPt a Φ F) (maxPsiTwoFixedPt a Φ F))
      (Set.Icc (minPsiTwoFixedPt a Φ F) (maxPsiTwoFixedPt a Φ F)) := by
  intro x hx
  have hmem_all : ∀ n : ℕ, returnMap a Φ F x ∈
      Set.Icc (lowerBoundSeq a Φ F n) (upperBoundSeq a Φ F n) := by
    intro n
    refine mapsTo_returnMap_Icc_boundSeq ha hΦ hF hΦ_mono hF_anti n ⟨?_, ?_⟩
    · exact (lowerBoundSeq_le_minPsiTwoFixedPt ha hΦ hF hΦ_mono hF_anti n).trans hx.1
    · exact hx.2.trans (maxPsiTwoFixedPt_le_upperBoundSeq ha hΦ hF n)
  rw [Set.mem_Icc, minPsiTwoFixedPt_def, maxPsiTwoFixedPt_def]
  exact ⟨ciSup_le fun n ↦ (hmem_all n).1, le_ciInf fun n ↦ (hmem_all n).2⟩

/-- Asymptotic $\Psi$-duality inequalities
$\Psi(\limsup_{n \to \infty} x_n) \le \liminf_{n \to \infty} x_n$ and
$\limsup_{n \to \infty} x_n \le \Psi(\liminf_{n \to \infty} x_n)$ for every nonnegative initial
state $x_0 \ge 0$. -/
private lemma auxPsi_limsup_and_liminf_preStateSeq_bounds {a Φ₁ x₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (hx₀ : 0 ≤ x₀) :
    let ell := Filter.liminf (preStateSeq a Φ F x₀) atTop
    let capL := Filter.limsup (preStateSeq a Φ F x₀) atTop
    0 < ell ∧ ell ≤ capL ∧
      auxPsi a Φ F capL ≤ ell ∧ capL ≤ auxPsi a Φ F ell := by
  intro ell capL
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx)
  have hF_hi : ∀ x ≥ 0, F x ≤ F 0 := fun x hx ↦ hF_anti le_rfl hx hx
  have hbdd_le := isBoundedUnder_le_preStateSeq ha hΦ₁ hΦ hF hF_hi hx₀
  have hbdd_ge := isBoundedUnder_ge_preStateSeq (a := a) (Φ := Φ) hF hx₀
  have hcob_le := isCoboundedUnder_le_preStateSeq (a := a) (Φ := Φ) hF hx₀
  have hcob_ge := isCoboundedUnder_ge_preStateSeq ha hΦ₁ hΦ hF hF_hi hx₀
  have hell_nonneg : 0 ≤ ell :=
    le_liminf_of_le hcob_ge (Filter.Eventually.of_forall (preStateSeq_nonneg hF hx₀))
  have hell_le_L : ell ≤ capL := liminf_le_limsup hbdd_le hbdd_ge
  have hL_nonneg : 0 ≤ capL := hell_nonneg.trans hell_le_L
  have hΨ_cont := continuousOn_auxPsi ha hΦ_pos hΦ_cont hF_cont
  have hanti := antitoneOn_auxPsi ha hΦ_pos (fun x hx ↦ (hF x hx).le) hΦ_mono hF_anti
  set r := Real.exp (a * Φ₁)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₁)
  have hΨL_le_ell : auxPsi a Φ F capL ≤ ell := by
    by_contra! hlt
    set ζ := (ell + auxPsi a Φ F capL) / 2
    have hζ_gt : ell < ζ := by dsimp only [ζ]; linarith
    have hζ_lt : ζ < auxPsi a Φ F capL := by dsimp only [ζ]; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousOn_iff.mp hΨ_cont capL hL_nonneg (auxPsi a Φ F capL - ζ)
        (sub_pos.mpr hζ_lt)
    set y := capL + δ / 2
    have hy_nonneg : 0 ≤ y := by dsimp only [y]; linarith
    have hy_gt : capL < y := by dsimp only [y]; linarith
    have hΨy_gt : ζ < auxPsi a Φ F y := by
      have hdist : dist y capL < δ := by
        rw [Real.dist_eq, show y - capL = δ / 2 by dsimp only [y]; ring,
          abs_of_pos (half_pos hδ_pos)]
        linarith
      have hclose := hδ y hy_nonneg hdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    set ε := (1 - r) / 2 * (ζ - ell)
    have hε_pos : 0 < ε := mul_pos (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((eventually_lt_of_limsup_lt hy_gt hbdd_le).and
        (eventually_lt_of_lt_liminf (by linarith : ell - ε < ell) hbdd_ge))
    have hlow_bound : ζ + r * (ell - ε - ζ) ≤ ell := by
      refine le_liminf_of_le hcob_ge (eventually_atTop.mpr ⟨N + 1, fun m hm ↦ ?_⟩)
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      obtain ⟨hxn_lt, hxn_gt⟩ := hN n (by omega)
      set xn := preStateSeq a Φ F x₀ n
      have hxn_nonneg : 0 ≤ xn := preStateSeq_nonneg hF hx₀ n
      have hΨxn_gt : ζ < auxPsi a Φ F xn := hΨy_gt.trans_le (hanti hxn_nonneg hy_nonneg hxn_lt.le)
      have hexp_le : Real.exp (a * Φ xn) ≤ r :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hΦ xn hxn_nonneg) ha.le)
      have h1exp_pos : 0 < 1 - Real.exp (a * Φ xn) := sub_pos.mpr (lt_of_le_of_lt hexp_le hr_lt)
      rw [preStateSeq_succ, returnMap_eq_convex_auxPsi ha (hΦ_pos xn hxn_nonneg)]
      have hstep1 : ζ + Real.exp (a * Φ xn) * (xn - ζ) ≤
          Real.exp (a * Φ xn) * xn + (1 - Real.exp (a * Φ xn)) * auxPsi a Φ F xn := by
        linarith [mul_le_mul_of_nonneg_left hΨxn_gt.le h1exp_pos.le]
      have hstep2 : ζ + r * (ell - ε - ζ) ≤ ζ + Real.exp (a * Φ xn) * (xn - ζ) := by
        rcases le_or_gt 0 (xn - ζ) with hge | hlt_sub
        · linarith [mul_neg_of_pos_of_neg hr_pos (by linarith : ell - ε - ζ < 0),
            mul_nonneg (Real.exp_pos (a * Φ xn)).le hge]
        · linarith [mul_le_mul_of_nonpos_right hexp_le hlt_sub.le,
            mul_le_mul_of_nonneg_left (by linarith : ell - ε - ζ ≤ xn - ζ) hr_pos.le]
      exact hstep2.trans hstep1
    have hgap : 0 < (ζ - ell) * (1 - r) * (1 - r / 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hid : ζ + r * (ell - ε - ζ) - ell = (ζ - ell) * (1 - r) * (1 - r / 2) := by
      dsimp only [ε]; ring
    linarith
  have hell_pos : 0 < ell :=
    (auxPsi_pos ha (hΦ_pos capL hL_nonneg) (hF capL hL_nonneg)).trans_le hΨL_le_ell
  have hL_le_Ψell : capL ≤ auxPsi a Φ F ell := by
    by_contra! hlt
    set η := (auxPsi a Φ F ell + capL) / 2
    have hη_gt : auxPsi a Φ F ell < η := by dsimp only [η]; linarith
    have hη_lt : η < capL := by dsimp only [η]; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousOn_iff.mp hΨ_cont ell hell_pos.le (η - auxPsi a Φ F ell)
        (sub_pos.mpr hη_gt)
    set y := max 0 (ell - δ / 2)
    have hy_nonneg : 0 ≤ y := le_max_left _ _
    have hy_lt : y < ell := max_lt hell_pos (by linarith)
    have hΨy_lt : auxPsi a Φ F y < η := by
      have hdist : dist y ell < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have hle1 : ell - δ / 2 ≤ y := le_max_right _ _
        constructor <;> linarith
      have hclose := hδ y hy_nonneg hdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    set ε := (1 - r) / 2 * (capL - η)
    have hε_pos : 0 < ε := mul_pos (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((eventually_lt_of_lt_liminf hy_lt hbdd_ge).and
        (eventually_lt_of_limsup_lt (by linarith : capL < capL + ε) hbdd_le))
    have hhi_bound : capL ≤ η + r * (capL + ε - η) := by
      refine limsup_le_of_le hcob_le (eventually_atTop.mpr ⟨N + 1, fun m hm ↦ ?_⟩)
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      obtain ⟨hxn_gt, hxn_lt⟩ := hN n (by omega)
      set xn := preStateSeq a Φ F x₀ n
      have hxn_nonneg : 0 ≤ xn := preStateSeq_nonneg hF hx₀ n
      have hΨxn_lt : auxPsi a Φ F xn < η := (hanti hy_nonneg hxn_nonneg hxn_gt.le).trans_lt hΨy_lt
      have hexp_le : Real.exp (a * Φ xn) ≤ r :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hΦ xn hxn_nonneg) ha.le)
      have h1exp_pos : 0 < 1 - Real.exp (a * Φ xn) := sub_pos.mpr (lt_of_le_of_lt hexp_le hr_lt)
      rw [preStateSeq_succ, returnMap_eq_convex_auxPsi ha (hΦ_pos xn hxn_nonneg)]
      have hstep1 : Real.exp (a * Φ xn) * xn + (1 - Real.exp (a * Φ xn)) * auxPsi a Φ F xn ≤
          η + Real.exp (a * Φ xn) * (xn - η) := by
        linarith [mul_le_mul_of_nonneg_left hΨxn_lt.le h1exp_pos.le]
      have hstep2 : η + Real.exp (a * Φ xn) * (xn - η) ≤ η + r * (capL + ε - η) := by
        rcases le_or_gt 0 (xn - η) with hge | hlt_sub
        · linarith [mul_le_mul_of_nonneg_right hexp_le hge,
            mul_le_mul_of_nonneg_left (by linarith : xn - η ≤ capL + ε - η) hr_pos.le]
        · linarith [mul_neg_of_pos_of_neg (Real.exp_pos (a * Φ xn)) hlt_sub,
            mul_pos hr_pos (by linarith : 0 < capL + ε - η)]
      exact hstep1.trans hstep2
    have hgap : 0 < (capL - η) * (1 - r) * (1 - r / 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hid : capL - (η + r * (capL + ε - η)) = (capL - η) * (1 - r) * (1 - r / 2) := by
      dsimp only [ε]; ring
    linarith
  exact ⟨hell_pos, hell_le_L, hΨL_le_ell, hL_le_Ψell⟩

/-- Global discrete lower attraction bound $m_* \le \liminf_{n \to \infty} x_n$ for every initial
state $x_0 \ge 0$ under continuous negative feedback with $\Phi(x) \ge \Phi_1 > 0$ and $F(x) > 0$
on $[0, \infty)$. -/
theorem minPsiTwoFixedPt_le_liminf_preStateSeq {a Φ₁ x₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (hx₀ : 0 ≤ x₀) :
    minPsiTwoFixedPt a Φ F ≤ Filter.liminf (preStateSeq a Φ F x₀) atTop := by
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx)
  obtain ⟨hell_pos, hell_le_L, hΨL_le_ell, hL_le_Ψell⟩ :=
    auxPsi_limsup_and_liminf_preStateSeq_bounds ha hΦ₁ hΦ hF hΦ_cont hF_cont hΦ_mono hF_anti hx₀
  exact (minMaxPsiTwo_bounds_of_auxPsi_sandwich ha hΦ_pos hF hΦ_mono hF_anti
    hell_pos.le hell_le_L hL_le_Ψell hΨL_le_ell).1

/-- Global discrete upper attraction bound $\limsup_{n \to \infty} x_n \le M_*$ for every initial
state $x_0 \ge 0$ under continuous negative feedback with $\Phi(x) \ge \Phi_1 > 0$ and $F(x) > 0$
on $[0, \infty)$. -/
theorem limsup_preStateSeq_le_maxPsiTwoFixedPt {a Φ₁ x₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (hx₀ : 0 ≤ x₀) :
    Filter.limsup (preStateSeq a Φ F x₀) atTop ≤ maxPsiTwoFixedPt a Φ F := by
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx)
  obtain ⟨hell_pos, hell_le_L, hΨL_le_ell, hL_le_Ψell⟩ :=
    auxPsi_limsup_and_liminf_preStateSeq_bounds ha hΦ₁ hΦ hF hΦ_cont hF_cont hΦ_mono hF_anti hx₀
  exact (minMaxPsiTwo_bounds_of_auxPsi_sandwich ha hΦ_pos hF hΦ_mono hF_anti
    hell_pos.le hell_le_L hL_le_Ψell hΨL_le_ell).2

/-- Tightened discrete post-impulse upper bound
$\limsup_{n \to \infty} x(t_n^+) \le \mathrm{e}^{-a \Phi(M_*)} M_*$ for every initial state
$x_0 \ge 0$ under continuous negative feedback. -/
theorem limsup_postStateSeq_le_exp_neg_mul_maxPsiTwoFixedPt {a Φ₁ x₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (hx₀ : 0 ≤ x₀) :
    Filter.limsup (postStateSeq a Φ F x₀) atTop ≤
      Real.exp (-a * Φ (maxPsiTwoFixedPt a Φ F)) * maxPsiTwoFixedPt a Φ F := by
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx)
  have hF_hi : ∀ x ≥ 0, F x ≤ F 0 := fun x hx ↦ hF_anti le_rfl hx hx
  have hbdd_pre := isBoundedUnder_le_preStateSeq ha hΦ₁ hΦ hF hF_hi hx₀
  have hcob_post := isCoboundedUnder_le_postStateSeq (a := a) (Φ := Φ) hF hx₀
  set MStar := maxPsiTwoFixedPt a Φ F
  have hM_pos : 0 < MStar :=
    (minPsiTwoFixedPt_pos ha hΦ_pos hF hΦ_mono hF_anti).trans_le
      (minPsiTwoFixedPt_le_maxPsiTwoFixedPt ha hΦ_pos hF hΦ_mono hF_anti)
  have hpre_sup := limsup_preStateSeq_le_maxPsiTwoFixedPt ha hΦ₁ hΦ hF
    hΦ_cont hF_cont hΦ_mono hF_anti hx₀
  let g : ℝ → ℝ := fun y ↦ Real.exp (-a * Φ y) * y
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hΦ_cont)).mul continuousOn_id
  by_contra! hlt
  set B := Filter.limsup (postStateSeq a Φ F x₀) atTop
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousOn_iff.mp hg_cont MStar hM_pos.le ((B - g MStar) / 2)
      (half_pos (sub_pos.mpr hlt))
  set y := MStar + δ / 2
  have hy_nonneg : 0 ≤ y := by dsimp only [y]; linarith
  have hy_gt : MStar < y := by dsimp only [y]; linarith
  have hgy_lt : g y < B := by
    have hdist : dist y MStar < δ := by
      rw [Real.dist_eq]
      have hsub : y - MStar = δ / 2 := by dsimp only [y]; ring
      rw [hsub, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hclose := hδ y hy_nonneg hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hev : ∀ᶠ n in atTop, preStateSeq a Φ F x₀ n < y :=
    eventually_lt_of_limsup_lt (hpre_sup.trans_lt hy_gt) hbdd_pre
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hB_le : B ≤ g y := by
    refine limsup_le_of_le hcob_post ?_
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [postStateSeq_eq_exp_neg_mul_succ]
    have hxn_nonneg := preStateSeq_nonneg (a := a) (Φ := Φ) hF hx₀ n
    have hxn1_nonneg := preStateSeq_nonneg (a := a) (Φ := Φ) hF hx₀ (n + 1)
    have hxn_le : preStateSeq a Φ F x₀ n ≤ y := (hN n hn).le
    have hxn1_le : preStateSeq a Φ F x₀ (n + 1) ≤ y := (hN (n + 1) (Nat.le_succ_of_le hn)).le
    have hΦ_le : Φ (preStateSeq a Φ F x₀ n) ≤ Φ y := hΦ_mono hxn_nonneg hy_nonneg hxn_le
    have hexp_le : Real.exp (-a * Φ (preStateSeq a Φ F x₀ n)) ≤ Real.exp (-a * Φ y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΦ_le (neg_nonneg.mpr ha.le))
    exact mul_le_mul hexp_le hxn1_le hxn1_nonneg (Real.exp_pos _).le
  linarith

/-- Tightened continuous-time ultimate bounds
$m_* \le \liminf_{t \to \infty} x(t) \le \limsup_{t \to \infty} x(t) \le
\mathrm{e}^{-a \Phi(M_*)} M_*$ for `closedLoopSol` under continuous negative feedback. -/
theorem tightened_ultimate_bounds_closedLoopSol {a Φ₁ x_init t₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (hx : 0 < x_init) :
    minPsiTwoFixedPt a Φ F ≤ Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop ∧
      Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop ≤
        Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop ∧
      Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop ≤
        Real.exp (-a * Φ (maxPsiTwoFixedPt a Φ F)) * maxPsiTwoFixedPt a Φ F := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hF_hi : ∀ x ≥ 0, F x ≤ F 0 := fun x hx' ↦ hF_anti le_rfl hx' hx'
  have hbdd_pre := isBoundedUnder_le_preStateSeq ha hΦ₁ hΦ hF hF_hi hx₀
  have hbdd_post := isBoundedUnder_le_postStateSeq ha hΦ₁ hΦ hF hF_hi hx₀
  have hbdd_sol_le := isBoundedUnder_le_closedLoopSol (t₀ := t₀) ha hΦ₁ hΦ hF hF_hi hx
  have hbdd_sol_ge := isBoundedUnder_ge_closedLoopSol (a := a) (t₀ := t₀) hΦ₁ hΦ hF hx
  refine ⟨?_, liminf_le_limsup hbdd_sol_le hbdd_sol_ge, ?_⟩
  · rw [liminf_closedLoopSol_eq_liminf_preStateSeq ha hΦ₁ hΦ hF hx hbdd_pre]
    exact minPsiTwoFixedPt_le_liminf_preStateSeq ha hΦ₁ hΦ hF
      hΦ_cont hF_cont hΦ_mono hF_anti hx₀
  · rw [limsup_closedLoopSol_eq_limsup_postStateSeq ha hΦ₁ hΦ hF hx hbdd_post]
    exact limsup_postStateSeq_le_exp_neg_mul_maxPsiTwoFixedPt ha hΦ₁ hΦ hF
      hΦ_cont hF_cont hΦ_mono hF_anti hx₀

/-- Tightened continuous-time ultimate bounds for any genuine hybrid ODE solution
`(x, tSeq, xMinus)` satisfying `IsImpulsiveFeedbackSolution a Φ F x_init t₀` with
$x_{\mathrm{init}} > 0$ and $t_0 \ge 0$ under continuous negative feedback. -/
theorem IsImpulsiveFeedbackSolution.tightened_ultimate_bounds {a Φ₁ x_init t₀ : ℝ}
    {Φ F : ℝ → ℝ} {x : ℝ → ℝ} {tSeq xMinus : ℕ → ℝ}
    (hsol : IsImpulsiveFeedbackSolution a Φ F x_init t₀ x tSeq xMinus)
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (hx : 0 < x_init) (ht₀ : 0 ≤ t₀) :
    minPsiTwoFixedPt a Φ F ≤ Filter.liminf x atTop ∧
      Filter.liminf x atTop ≤ Filter.limsup x atTop ∧
      Filter.limsup x atTop ≤
        Real.exp (-a * Φ (maxPsiTwoFixedPt a Φ F)) * maxPsiTwoFixedPt a Φ F := by
  have heq_all := (hsol.eq_closedLoopSol ht₀).2.2
  have heq : x =ᶠ[atTop] closedLoopSol a Φ F x_init t₀ := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact heq_all t ht
  rw [liminf_congr heq, limsup_congr heq]
  exact tightened_ultimate_bounds_closedLoopSol ha hΦ₁ hΦ hF hΦ_cont hF_cont hΦ_mono hF_anti hx

/-! ### 3. Fixed-point enclosure, global convergence when $m_* = M_*$, and periodic orbits -/

/-- Every nonnegative fixed point $x_*$ of `returnMap` under negative feedback is also a fixed
point of `auxPsi` and lies in $[m_*, M_*]$. -/
theorem fixedPt_mem_Icc_minMaxPsiTwo {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    {xStar : ℝ} (hxStar : 0 ≤ xStar) (hfp : returnMap a Φ F xStar = xStar) :
    auxPsi a Φ F xStar = xStar ∧
      xStar ∈ Set.Icc (minPsiTwoFixedPt a Φ F) (maxPsiTwoFixedPt a Φ F) := by
  have hΨ : auxPsi a Φ F xStar = xStar :=
    (fixedPt_returnMap_iff_fixedPt_auxPsi ha (hΦ xStar hxStar)).mp hfp
  exact ⟨hΨ, minMaxPsiTwo_bounds_of_auxPsi_sandwich ha hΦ hF hΦ_mono hF_anti
    hxStar le_rfl hΨ.symm.le hΨ.le⟩

/-- When $m_* = M_*$, $m_*$ is a fixed point of `returnMap` and every sampled trajectory
`preStateSeq a Φ F x₀` starting at $x_0 \ge 0$ converges to $m_*$. -/
theorem tendsto_preStateSeq_of_minPsiTwo_eq_maxPsiTwo {a Φ₁ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (heq : minPsiTwoFixedPt a Φ F = maxPsiTwoFixedPt a Φ F) :
    returnMap a Φ F (minPsiTwoFixedPt a Φ F) = minPsiTwoFixedPt a Φ F ∧
      ∀ x₀ ≥ 0, Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 (minPsiTwoFixedPt a Φ F)) := by
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx)
  have hF_hi : ∀ x ≥ 0, F x ≤ F 0 := fun x hx ↦ hF_anti le_rfl hx hx
  have hfp : returnMap a Φ F (minPsiTwoFixedPt a Φ F) = minPsiTwoFixedPt a Φ F := by
    have hmaps := mapsTo_returnMap_Icc_minMaxPsiTwo ha hΦ_pos hF hΦ_mono hF_anti
    have hmem : minPsiTwoFixedPt a Φ F ∈
        Set.Icc (minPsiTwoFixedPt a Φ F) (maxPsiTwoFixedPt a Φ F) :=
      ⟨le_rfl, heq.le⟩
    have hQ := hmaps hmem
    rw [← heq] at hQ
    exact le_antisymm hQ.2 hQ.1
  refine ⟨hfp, fun x₀ hx₀ ↦ ?_⟩
  have hbdd_le := isBoundedUnder_le_preStateSeq ha hΦ₁ hΦ hF hF_hi hx₀
  have hbdd_ge := isBoundedUnder_ge_preStateSeq (a := a) (Φ := Φ) hF hx₀
  have hlo := minPsiTwoFixedPt_le_liminf_preStateSeq ha hΦ₁ hΦ hF
    hΦ_cont hF_cont hΦ_mono hF_anti hx₀
  have hhi := limsup_preStateSeq_le_maxPsiTwoFixedPt ha hΦ₁ hΦ hF
    hΦ_cont hF_cont hΦ_mono hF_anti hx₀
  rw [← heq] at hhi
  have hle := liminf_le_limsup hbdd_le hbdd_ge
  exact tendsto_of_liminf_eq_limsup (le_antisymm (hle.trans hhi) hlo)
    (le_antisymm hhi (hlo.trans hle)) hbdd_le hbdd_ge

/-- When $m_* = M_*$, every admissible continuous-time trajectory `closedLoopSol a Φ F x_init t₀`
($x_{\mathrm{init}} > 0$) has converging post-impulse states $x(t_n^+) \to m_* + F(m_*)$,
converging inter-impulse periods $t_{n+1} - t_n \to \Phi(m_*)$, and exact steady-state extrema
$\liminf_{t \to \infty} x(t) = m_*$ and $\limsup_{t \to \infty} x(t) = m_* + F(m_*)$. -/
theorem liminf_limsup_closedLoopSol_of_minPsiTwo_eq_maxPsiTwo {a Φ₁ x_init t₀ : ℝ}
    {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (heq : minPsiTwoFixedPt a Φ F = maxPsiTwoFixedPt a Φ F) (hx : 0 < x_init) :
    let x₀ := initialPreState a x_init t₀
    let mStar := minPsiTwoFixedPt a Φ F
    Tendsto (postStateSeq a Φ F x₀) atTop (𝓝 (mStar + F mStar)) ∧
      Tendsto (fun n ↦ firingTime a Φ F t₀ x₀ (n + 1) - firingTime a Φ F t₀ x₀ n)
        atTop (𝓝 (Φ mStar)) ∧
      Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop = mStar ∧
      Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop = mStar + F mStar := by
  intro x₀ mStar
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx' ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx')
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hm_pos : 0 < mStar := minPsiTwoFixedPt_pos ha hΦ_pos hF hΦ_mono hF_anti
  have htend_pre : Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 mStar) :=
    (tendsto_preStateSeq_of_minPsiTwo_eq_maxPsiTwo ha hΦ₁ hΦ hF
      hΦ_cont hF_cont hΦ_mono hF_anti heq).2 x₀ hx₀
  have htend_F : Tendsto (fun n ↦ F (preStateSeq a Φ F x₀ n)) atTop (𝓝 (F mStar)) :=
    (hF_cont.continuousAt (Ici_mem_nhds hm_pos)).tendsto.comp htend_pre
  have htend_Φ : Tendsto (fun n ↦ Φ (preStateSeq a Φ F x₀ n)) atTop (𝓝 (Φ mStar)) :=
    (hΦ_cont.continuousAt (Ici_mem_nhds hm_pos)).tendsto.comp htend_pre
  have htend_post : Tendsto (postStateSeq a Φ F x₀) atTop (𝓝 (mStar + F mStar)) := by
    rw [funext (postStateSeq_def a Φ F x₀)]
    exact htend_pre.add htend_F
  have htend_dt : Tendsto
      (fun n ↦ firingTime a Φ F t₀ x₀ (n + 1) - firingTime a Φ F t₀ x₀ n)
      atTop (𝓝 (Φ mStar)) := by
    rwa [funext (firingTime_sub_eq a Φ F t₀ x₀)]
  refine ⟨htend_post, htend_dt, ?_, ?_⟩
  · rw [liminf_closedLoopSol_eq_liminf_preStateSeq ha hΦ₁ hΦ hF hx htend_pre.isBoundedUnder_le]
    exact htend_pre.liminf_eq
  · rw [limsup_closedLoopSol_eq_limsup_postStateSeq ha hΦ₁ hΦ hF hx htend_post.isBoundedUnder_le]
    exact htend_post.limsup_eq

/-- Every periodic solution ($p \ge 1$, $x_0 \ge 0$) of the discrete return map $x_{n+1} = Q(x_n)$
under negative feedback stays inside the forward-invariant interval $[m_*, M_*]$. -/
theorem periodicPt_mem_Icc_minMaxPsiTwo {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    {p : ℕ} (hp : 1 ≤ p) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hper : Function.IsPeriodicPt (returnMap a Φ F) p x₀) :
    x₀ ∈ Set.Icc (minPsiTwoFixedPt a Φ F) (maxPsiTwoFixedPt a Φ F) ∧
      ∀ n : ℕ, preStateSeq a Φ F x₀ n ∈
        Set.Icc (minPsiTwoFixedPt a Φ F) (maxPsiTwoFixedPt a Φ F) := by
  have hanti := antitoneOn_auxPsi ha hΦ (fun x hx ↦ (hF x hx).le) hΦ_mono hF_anti
  have hper_eq : preStateSeq a Φ F x₀ p = x₀ := by
    rw [preStateSeq_def]
    exact hper
  have hmod : ∀ n : ℕ, preStateSeq a Φ F x₀ n = preStateSeq a Φ F x₀ (n % p) := by
    have hmul : ∀ k q : ℕ, preStateSeq a Φ F x₀ (k + p * q) = preStateSeq a Φ F x₀ k := by
      intro k q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, preStateSeq_def, Function.iterate_add_apply, hper,
          ← preStateSeq_def, ih]
    intro n
    conv_lhs => rw [(Nat.mod_add_div n p).symm]
    exact hmul (n % p) (n / p)
  let S : Finset ℝ := (Finset.range p).image (preStateSeq a Φ F x₀)
  have hS_ne : S.Nonempty := by
    refine ⟨preStateSeq a Φ F x₀ 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr ?_, rfl⟩⟩
    omega
  let u := S.min' hS_ne
  let v := S.max' hS_ne
  have huv : u ≤ v := Finset.min'_le S v (Finset.max'_mem S hS_ne)
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
  have hi_lt : i < p := Finset.mem_range.mp hi_mem
  have hj_lt : j < p := Finset.mem_range.mp hj_mem
  have hu_eq : preStateSeq a Φ F x₀ i = u := hi_eq
  have hv_eq : preStateSeq a Φ F x₀ j = v := hj_eq
  have hu_nonneg : 0 ≤ u := hu_eq ▸ preStateSeq_nonneg (a := a) (Φ := Φ) hF hx₀ i
  have hv_nonneg : 0 ≤ v := hu_nonneg.trans huv
  have hpred : ∀ k < p, ∃ r < p, preStateSeq a Φ F x₀ k =
      returnMap a Φ F (preStateSeq a Φ F x₀ r) := by
    intro k hk
    cases k with
    | zero =>
      refine ⟨p - 1, by omega, ?_⟩
      have hp_eq : p = (p - 1) + 1 := by omega
      conv_lhs => rw [preStateSeq_zero, ← hper_eq, hp_eq]
      exact preStateSeq_succ a Φ F x₀ (p - 1)
    | succ r =>
      exact ⟨r, by omega, preStateSeq_succ a Φ F x₀ r⟩
  obtain ⟨r, hr_lt, hur_eq⟩ := hpred i hi_lt
  obtain ⟨s, hs_lt, hvs_eq⟩ := hpred j hj_lt
  have hxr_mem : preStateSeq a Φ F x₀ r ∈ S :=
    Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt, rfl⟩
  have hxs_mem : preStateSeq a Φ F x₀ s ∈ S :=
    Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, rfl⟩
  have hxr_nonneg := preStateSeq_nonneg (a := a) (Φ := Φ) hF hx₀ r
  have hxs_nonneg := preStateSeq_nonneg (a := a) (Φ := Φ) hF hx₀ s
  have hΨvu : auxPsi a Φ F v ≤ u := by
    set xr := preStateSeq a Φ F x₀ r
    have hxr_ge : u ≤ xr := Finset.min'_le S xr hxr_mem
    have hxr_le : xr ≤ v := Finset.le_max' S xr hxr_mem
    have hΨ_ge : auxPsi a Φ F v ≤ auxPsi a Φ F xr := hanti hxr_nonneg hv_nonneg hxr_le
    have h1exp : 0 < 1 - Real.exp (a * Φ xr) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha (hΦ xr hxr_nonneg)))
    have hQ : u = Real.exp (a * Φ xr) * xr + (1 - Real.exp (a * Φ xr)) * auxPsi a Φ F xr := by
      rw [← hu_eq, hur_eq, returnMap_eq_convex_auxPsi ha (hΦ xr hxr_nonneg)]
    have hexp_ge : Real.exp (a * Φ xr) * u ≤ Real.exp (a * Φ xr) * xr :=
      mul_le_mul_of_nonneg_left hxr_ge (Real.exp_pos _).le
    have hΨ_mul : (1 - Real.exp (a * Φ xr)) * auxPsi a Φ F v ≤
        (1 - Real.exp (a * Φ xr)) * auxPsi a Φ F xr :=
      mul_le_mul_of_nonneg_left hΨ_ge h1exp.le
    have hprod_nonneg : 0 ≤ (1 - Real.exp (a * Φ xr)) * (u - auxPsi a Φ F v) := by linarith
    linarith [nonneg_of_mul_nonneg_right hprod_nonneg h1exp]
  have hvΨu : v ≤ auxPsi a Φ F u := by
    set xs := preStateSeq a Φ F x₀ s
    have hxs_ge : u ≤ xs := Finset.min'_le S xs hxs_mem
    have hxs_le : xs ≤ v := Finset.le_max' S xs hxs_mem
    have hΨ_le : auxPsi a Φ F xs ≤ auxPsi a Φ F u := hanti hu_nonneg hxs_nonneg hxs_ge
    have h1exp : 0 < 1 - Real.exp (a * Φ xs) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha (hΦ xs hxs_nonneg)))
    have hQ : v = Real.exp (a * Φ xs) * xs + (1 - Real.exp (a * Φ xs)) * auxPsi a Φ F xs := by
      rw [← hv_eq, hvs_eq, returnMap_eq_convex_auxPsi ha (hΦ xs hxs_nonneg)]
    have hexp_le : Real.exp (a * Φ xs) * xs ≤ Real.exp (a * Φ xs) * v :=
      mul_le_mul_of_nonneg_left hxs_le (Real.exp_pos _).le
    have hΨ_mul : (1 - Real.exp (a * Φ xs)) * auxPsi a Φ F xs ≤
        (1 - Real.exp (a * Φ xs)) * auxPsi a Φ F u :=
      mul_le_mul_of_nonneg_left hΨ_le h1exp.le
    have hprod_nonneg : 0 ≤ (1 - Real.exp (a * Φ xs)) * (auxPsi a Φ F u - v) := by linarith
    linarith [nonneg_of_mul_nonneg_right hprod_nonneg h1exp]
  obtain ⟨hm_u, hv_M⟩ := minMaxPsiTwo_bounds_of_auxPsi_sandwich ha hΦ hF hΦ_mono hF_anti
    hu_nonneg huv hvΨu hΨvu
  have hall : ∀ n : ℕ, preStateSeq a Φ F x₀ n ∈
      Set.Icc (minPsiTwoFixedPt a Φ F) (maxPsiTwoFixedPt a Φ F) := by
    intro n
    rw [hmod n]
    have hmem : preStateSeq a Φ F x₀ (n % p) ∈ S :=
      Finset.mem_image.mpr ⟨n % p, Finset.mem_range.mpr (Nat.mod_lt n (by omega)), rfl⟩
    exact ⟨hm_u.trans (Finset.min'_le S _ hmem), (Finset.le_max' S _ hmem).trans hv_M⟩
  exact ⟨by simpa using hall 0, hall⟩

/-! ### 4. Derivative upper bound and uniqueness of the 1-cycle -/

/-- Exact derivative formula
$Q'(x) = a \Phi'(x) Q(x) + \mathrm{e}^{a \Phi(x)} (1 + F'(x))$ for `returnMap` at any point $x$
where $\Phi$ and $F$ have derivatives `dΦ` and `dF`. -/
theorem hasDerivAt_returnMap {a x dΦ dF : ℝ} {Φ F : ℝ → ℝ}
    (hΦ : HasDerivAt Φ dΦ x) (hF : HasDerivAt F dF x) :
    HasDerivAt (returnMap a Φ F)
      (a * dΦ * returnMap a Φ F x + Real.exp (a * Φ x) * (1 + dF)) x := by
  have hexp : HasDerivAt (fun y ↦ Real.exp (a * Φ y)) (Real.exp (a * Φ x) * (a * dΦ)) x :=
    (hΦ.const_mul a).exp
  have hsum : HasDerivAt (fun y ↦ y + F y) (1 + dF) x :=
    (hasDerivAt_id x).add hF
  have hprod : HasDerivAt (fun y ↦ Real.exp (a * Φ y) * (y + F y))
      (Real.exp (a * Φ x) * (a * dΦ) * (x + F x) + Real.exp (a * Φ x) * (1 + dF)) x :=
    hexp.mul hsum
  have hret := hprod.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ returnMap_def a Φ F y)
  convert hret using 1
  rw [returnMap_def]
  ring

/-- Pointwise negative-feedback derivative upper bound
$Q'(x) \le \mathrm{e}^{a \Phi_1} < 1$ when $a < 0$, $0 < \Phi_1 \le \Phi(x)$, $x \ge 0$,
$F(x) > 0$, $\Phi'(x) \ge 0$, and $F'(x) \le 0$. -/
theorem deriv_returnMap_le_exp_of_negativeFeedback {a Φ₁ x dΦ dF : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦx : Φ₁ ≤ Φ x) (hx : 0 ≤ x) (hFx : 0 < F x)
    (hderivΦ : HasDerivAt Φ dΦ x) (hderivF : HasDerivAt F dF x)
    (hdΦ : 0 ≤ dΦ) (hdF : dF ≤ 0) :
    deriv (returnMap a Φ F) x ≤ Real.exp (a * Φ₁) ∧ Real.exp (a * Φ₁) < 1 := by
  rw [(hasDerivAt_returnMap hderivΦ hderivF).deriv]
  have hQ_pos : 0 < returnMap a Φ F x := returnMap_pos hx hFx
  have hterm1 : a * dΦ * returnMap a Φ F x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha.le hdΦ) hQ_pos.le
  have hterm2 : Real.exp (a * Φ x) * (1 + dF) ≤ Real.exp (a * Φ x) := by
    have h1 : 1 + dF ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hexp_le : Real.exp (a * Φ x) ≤ Real.exp (a * Φ₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hΦx ha.le)
  have hexp_lt : Real.exp (a * Φ₁) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₁)
  exact ⟨by linarith, hexp_lt⟩

/-- Sign helper for derivatives of monotone and antitone functions at positive points. -/
private lemma deriv_nonneg_of_monotoneOn_Ici {f : ℝ → ℝ} {x d : ℝ}
    (hmono : MonotoneOn f (Set.Ici 0)) (hx : 0 < x) (hd : HasDerivAt f d x) :
    0 ≤ d := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hx_nonneg : (0 : ℝ) ≤ x := hx.le
  have hxt_nonneg : (0 : ℝ) ≤ x + t := by linarith
  have hle : f x ≤ f (x + t) := hmono hx_nonneg hxt_nonneg (by linarith)
  exact smul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hle)

/-- Almost-everywhere differentiability and derivative upper bound
$Q'(x) \le \mathrm{e}^{a \Phi_1} < 1$ on $[0, \infty)$ for locally Lipschitz modulation functions
$\Phi, F$ in the negative feedback regime. -/
theorem ae_deriv_returnMap_le_exp {a Φ₁ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x →
      DifferentiableAt ℝ (returnMap a Φ F) x ∧
        deriv (returnMap a Φ F) x ≤ Real.exp (a * Φ₁)) ∧
      Real.exp (a * Φ₁) < 1 := by
  have hae_Φ : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioi (0 : ℝ) → DifferentiableAt ℝ Φ x :=
    (hΦ_lip.mono Set.Ioi_subset_Ici_self).ae_differentiableAt_of_mem isOpen_Ioi
  have hae_F : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioi (0 : ℝ) → DifferentiableAt ℝ F x :=
    (hF_lip.mono Set.Ioi_subset_Ici_self).ae_differentiableAt_of_mem isOpen_Ioi
  have hae_ne0 : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (0 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    simp
  have hexp_lt : Real.exp (a * Φ₁) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₁)
  refine ⟨?_, hexp_lt⟩
  filter_upwards [hae_Φ, hae_F, hae_ne0] with x hdΦ hdF hne0 hx_nonneg
  have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg hne0.symm
  have hΦ_da : HasDerivAt Φ (deriv Φ x) x := (hdΦ hx_pos).hasDerivAt
  have hF_da : HasDerivAt F (deriv F x) x := (hdF hx_pos).hasDerivAt
  have hdΦ_nonneg : 0 ≤ deriv Φ x := deriv_nonneg_of_monotoneOn_Ici hΦ_mono hx_pos hΦ_da
  have hdF_nonpos : deriv F x ≤ 0 := by
    have hneg_mono : MonotoneOn (fun y ↦ -F y) (Set.Ici 0) :=
      fun u hu v hv huv ↦ neg_le_neg (hF_anti hu hv huv)
    have hneg_pos := deriv_nonneg_of_monotoneOn_Ici hneg_mono hx_pos hF_da.neg
    linarith
  exact ⟨(hasDerivAt_returnMap hΦ_da hF_da).differentiableAt,
    (deriv_returnMap_le_exp_of_negativeFeedback ha hΦ₁ (hΦ x hx_nonneg) hx_nonneg
      (hF x hx_nonneg) hΦ_da hF_da hdΦ_nonneg hdF_nonpos).1⟩

/-- One-sided global contraction upgrade under negative feedback: if $Q'(x) \ge -q$ almost
everywhere on $[0, \infty)$ with $q < 1$, then $|Q'(x)| \le \max(q, \mathrm{e}^{a \Phi_1}) < 1$
almost everywhere on $[0, \infty)$. -/
theorem ae_abs_deriv_returnMap_le_max_of_neg_le {a Φ₁ q : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (hq : q < 1) (hlow : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x → -q ≤ deriv (returnMap a Φ F) x) :
    (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x →
      |deriv (returnMap a Φ F) x| ≤ max q (Real.exp (a * Φ₁))) ∧
      max q (Real.exp (a * Φ₁)) < 1 := by
  obtain ⟨hae_up, hexp_lt⟩ :=
    ae_deriv_returnMap_le_exp ha hΦ₁ hΦ hF hΦ_lip hF_lip hΦ_mono hF_anti
  refine ⟨?_, max_lt hq hexp_lt⟩
  filter_upwards [hlow, hae_up] with x hx_lo hx_hi hx_nonneg
  refine abs_le.mpr ⟨?_, (hx_hi hx_nonneg).2.trans (le_max_right q _)⟩
  have h1 := hx_lo hx_nonneg
  have h2 := le_max_left q (Real.exp (a * Φ₁))
  linarith

/-- Under negative feedback with $a < 0$, $\Phi > 0$, and $F > 0$ on $[0, \infty)$ (requiring no
Lipschitz or differentiability assumptions), the function $x \mapsto x - Q(x)$ is strictly
increasing on $[0, \infty)$. -/
theorem strictMonoOn_sub_returnMap {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    StrictMonoOn (fun x ↦ x - returnMap a Φ F x) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hsum_pos : 0 < x₂ + F x₂ := add_pos_of_nonneg_of_pos hx₂ (hF x₂ hx₂)
  have hexp_le : Real.exp (a * Φ x₂) ≤ Real.exp (a * Φ x₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hΦ_mono hx₁ hx₂ hlt.le) ha.le)
  have hF_le : F x₂ ≤ F x₁ := hF_anti hx₁ hx₂ hlt.le
  have hexp_lt_one : Real.exp (a * Φ x₁) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha (hΦ x₁ hx₁))
  have hQ_diff : returnMap a Φ F x₂ - returnMap a Φ F x₁ < x₂ - x₁ := by
    rw [returnMap_def, returnMap_def]
    have h1 : Real.exp (a * Φ x₂) * (x₂ + F x₂) ≤ Real.exp (a * Φ x₁) * (x₂ + F x₂) :=
      mul_le_mul_of_nonneg_right hexp_le hsum_pos.le
    have h2 : Real.exp (a * Φ x₁) * (x₂ + F x₂) ≤ Real.exp (a * Φ x₁) * (x₂ + F x₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have h3 : Real.exp (a * Φ x₁) * (x₂ - x₁) < 1 * (x₂ - x₁) :=
      mul_lt_mul_of_pos_right hexp_lt_one (sub_pos.mpr hlt)
    linarith
  linarith

/-- Under continuous negative feedback with $a < 0$, $\Phi > 0$, and $F > 0$ on $[0, \infty)$,
`returnMap a Φ F` admits a unique nonnegative fixed point $x_*$ (which is strictly positive and
lies in $[m_*, M_*]$). -/
theorem existsUnique_nonneg_fixedPt_of_negativeFeedback {a : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0)) :
    ∃! xStar : ℝ, 0 ≤ xStar ∧ returnMap a Φ F xStar = xStar := by
  set mStar := minPsiTwoFixedPt a Φ F
  set MStar := maxPsiTwoFixedPt a Φ F
  have hm_pos : 0 < mStar := minPsiTwoFixedPt_pos ha hΦ hF hΦ_mono hF_anti
  have hm_le_M : mStar ≤ MStar := minPsiTwoFixedPt_le_maxPsiTwoFixedPt ha hΦ hF hΦ_mono hF_anti
  have hmaps := mapsTo_returnMap_Icc_minMaxPsiTwo ha hΦ hF hΦ_mono hF_anti
  have hsub : Set.Icc mStar MStar ⊆ Set.Ici 0 := fun x hx ↦ hm_pos.le.trans hx.1
  let g : ℝ → ℝ := fun x ↦ returnMap a Φ F x - x
  have hg_cont : ContinuousOn g (Set.Icc mStar MStar) :=
    ((continuousOn_returnMap hΦ_cont hF_cont).mono hsub).sub continuousOn_id
  have hg_lo : 0 ≤ g mStar := sub_nonneg.mpr (hmaps ⟨le_rfl, hm_le_M⟩).1
  have hg_hi : g MStar ≤ 0 := sub_nonpos.mpr (hmaps ⟨hm_le_M, le_rfl⟩).2
  obtain ⟨xStar, hxStar, hg0⟩ :=
    intermediate_value_Icc' hm_le_M hg_cont ⟨hg_hi, hg_lo⟩
  have hstrict := strictMonoOn_sub_returnMap ha hΦ hF hΦ_mono hF_anti
  refine ⟨xStar, ⟨hm_pos.le.trans hxStar.1, sub_eq_zero.mp hg0⟩, ?_⟩
  rintro y ⟨hy_nonneg, hy_fp⟩
  refine hstrict.injOn hy_nonneg (hm_pos.le.trans hxStar.1) ?_
  simp only [hy_fp, sub_eq_zero.mp hg0, sub_self]

end Papers.arxiv_2604_01959.ImpulsiveCorridor
