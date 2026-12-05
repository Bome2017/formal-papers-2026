module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Optimal Control Near Pitchfork Criticality: Formulation and Spectral Preliminaries

Formalization of Sections 1 and 2.1 (linearization and spectral setup) of Pearson W. Miller,
*"Optimal control of symmetry-breaking dynamics near criticality"* (`arXiv:2607.16188`):

- Nonlinear controlled ODE on $\mathbb{R}^n$ with quadratic tracking Bolza objective
  (`bolzaRunningCost`, `bolzaTerminalCost`, `bolzaObjective`, `IsStateTrajectory`), bridged to
  `Dynamics.bolzaCost` and `Dynamics.IsPiecewiseAdmissibleProcess`, plus zero-cost minimizer
  uniqueness at $\varepsilon = 0$ (`unique_minimizer_at_criticality`).
- Critical linearization (`jacobianAt`, `jacobianAtOrigin`, `controlJacobianAtOrigin`), complex
  biorthogonal eigenpairs (`IsBiorthogonalEigenpairs`) with bilinear normalization
  $w_m \cdot v_n = \delta_{mn}$, spectral completeness, and a $3 \times 3$ counterexample witness
  to conjugate biorthogonality (`eq50CounterexampleMatrix`,
  `eq50_erratum_no_conjugate_biorthogonal`).

## Source correspondence

- `sec1_formulation.tex`: `\label{eq:pde_system}` (`IsStateTrajectory`),
  `\label{eq:cost_functional}`, `\label{eq:optimization_problem}` (`bolzaObjective`).
- `sec2_preliminaries.tex`: `\label{eq:ss}` (`jacobianAtOrigin`),
  `\label{assump:diag}` (`IsBiorthogonalEigenpairs`), and the $3 \times 3$ conjugate-
  biorthogonality counterexample (`eq50CounterexampleMatrix`).

## Formalization notes

- `sec2_preliminaries.tex` (Sec. 2.1) writes $w_m^i \overline{v_n^i} = \delta_{mn}$ alongside
  unconjugated left eigenvectors $w_m^i r^i{}_j = \lambda_m w_m^j$. For non-real eigenvalues
  ($\mathrm{Im}(\lambda) \neq 0$), $\overline{v}$ is a right eigenvector for $\overline{\lambda}$,
  forcing $w \cdot \overline{v} = 0$. Bilinear biorthogonality $w_m \cdot v_n = \delta_{mn}$
  (`IsBiorthogonalEigenpairs`) is consistent and is what Sections 3 and Appendix A actually use.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### Section 1: Controlled Dynamics and Bolza Objective -/

section ProblemFormulation

variable {n m : ℕ}

/-- Quadratic running tracking and control cost `L t c u = (1/2) * (ζ * ‖c - c*(t)‖² + ‖u‖²)`. -/
noncomputable def bolzaRunningCost (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (zeta t : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * (zeta * ‖c - c_star t‖ ^ 2 + ‖u‖ ^ 2)

lemma bolzaRunningCost_def (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (zeta : ℝ) :
    bolzaRunningCost (m := m) c_star zeta =
      fun t c u ↦ (1 / 2 : ℝ) * (zeta * ‖c - c_star t‖ ^ 2 + ‖u‖ ^ 2) := rfl

@[simp, grind =]
lemma bolzaRunningCost_apply (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (zeta t : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    bolzaRunningCost c_star zeta t c u =
      (1 / 2 : ℝ) * (zeta * ‖c - c_star t‖ ^ 2 + ‖u‖ ^ 2) := rfl

lemma bolzaRunningCost_nonneg {zeta : ℝ} (hzeta : 0 ≤ zeta)
    (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ bolzaRunningCost c_star zeta t c u := by
  rw [bolzaRunningCost_apply]; positivity

/-- Quadratic terminal tracking penalty `Φ c = (χ / 2) * ‖c - c*(T)‖²`. -/
noncomputable def bolzaTerminalCost (c_star_T : EuclideanSpace ℝ (Fin n)) (chi : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (chi / 2 : ℝ) * ‖c - c_star_T‖ ^ 2

lemma bolzaTerminalCost_def (c_star_T : EuclideanSpace ℝ (Fin n)) (chi : ℝ) :
    bolzaTerminalCost c_star_T chi = fun c ↦ (chi / 2 : ℝ) * ‖c - c_star_T‖ ^ 2 := rfl

@[simp, grind =]
lemma bolzaTerminalCost_apply (c_star_T : EuclideanSpace ℝ (Fin n)) (chi : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    bolzaTerminalCost c_star_T chi c = (chi / 2 : ℝ) * ‖c - c_star_T‖ ^ 2 := rfl

lemma bolzaTerminalCost_nonneg {chi : ℝ} (hchi : 0 ≤ chi)
    (c_star_T c : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bolzaTerminalCost c_star_T chi c := by
  rw [bolzaTerminalCost_apply]; positivity

/-- Quadratic tracking Bolza objective functional on `[0, T]`. -/
noncomputable def bolzaObjective (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (chi zeta T : ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Dynamics.bolzaCost (bolzaRunningCost c_star zeta) (bolzaTerminalCost (c_star T) chi) 0 T c u

lemma bolzaObjective_eq_bolzaCost (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (chi zeta T : ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    bolzaObjective c_star chi zeta T c u =
      Dynamics.bolzaCost (bolzaRunningCost c_star zeta) (bolzaTerminalCost (c_star T) chi)
        0 T c u := rfl

@[simp, grind =]
lemma bolzaObjective_apply (c_star : ℝ → EuclideanSpace ℝ (Fin n)) (chi zeta T : ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    bolzaObjective c_star chi zeta T c u =
      (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (zeta * ‖c t - c_star t‖ ^ 2 + ‖u t‖ ^ 2)) +
        (chi / 2 : ℝ) * ‖c T - c_star T‖ ^ 2 := rfl

/-- Nonnegativity of `bolzaObjective` for `chi, zeta, T ≥ 0`. -/
theorem bolzaObjective_nonneg {chi zeta T : ℝ} (hchi : 0 ≤ chi) (hzeta : 0 ≤ zeta) (hT : 0 ≤ T)
    (c_star : ℝ → EuclideanSpace ℝ (Fin n))
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ bolzaObjective c_star chi zeta T c u := by
  rw [bolzaObjective_apply]
  have hint : 0 ≤ ∫ t in (0 : ℝ)..T,
      (1 / 2 : ℝ) * (zeta * ‖c t - c_star t‖ ^ 2 + ‖u t‖ ^ 2) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ by positivity
  have hterm : 0 ≤ (chi / 2 : ℝ) * ‖c T - c_star T‖ ^ 2 := by positivity
  linarith

theorem bolzaObjective_zero (chi zeta T : ℝ) :
    bolzaObjective (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) chi zeta T
      (0 : ℝ → EuclideanSpace ℝ (Fin n)) (0 : ℝ → EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [bolzaObjective_apply]

lemma continuousOn_eq_zero_of_intervalIntegral_eq_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b)) (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint_zero : ∫ t in a..b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  have hf_int : IntegrableOn f (Ioc a b) := (hf_cont.intervalIntegrable_of_Icc hab.le).1
  rw [intervalIntegral.integral_of_le hab.le] at hint_zero
  have hae : f =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hf_nn t (Ioc_subset_Icc_self ht))
      hf_int).mp hint_zero
  intro t ht
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hf_nn t ht) (Ne.symm hne)
  have hmem := (hf_cont t ht).eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
  obtain ⟨δ, hδ_pos, hδ⟩ := hmem
  obtain ⟨s, hs_Ioo, hs_ball⟩ := Metric.mem_closure_iff.mp
    ((closure_Ioo hab.ne).symm ▸ ht : t ∈ closure (Ioo a b)) δ hδ_pos
  have hopen : IsOpen (Ioo a b ∩ Metric.ball t δ) := isOpen_Ioo.inter Metric.isOpen_ball
  have hmeas : 0 < volume (Ioo a b ∩ Metric.ball t δ) :=
    hopen.measure_pos volume ⟨s, hs_Ioo, by simpa only [Metric.mem_ball, dist_comm] using hs_ball⟩
  have hae_sub : ∀ᵐ y ∂(volume.restrict (Ioo a b ∩ Metric.ball t δ)), f y = 0 :=
    ae_mono (Measure.restrict_mono (fun y (hy : y ∈ Ioo a b ∩ Metric.ball t δ) ↦
      Ioo_subset_Ioc_self hy.1) le_rfl) hae
  have hpos_sub : ∀ y ∈ Ioo a b ∩ Metric.ball t δ, f y ≠ 0 := fun y hy ↦
    (hδ hy.2 (Ioo_subset_Icc_self hy.1)).ne'
  have hemp := ae_iff.mp hae_sub
  rw [Measure.restrict_apply' hopen.measurableSet] at hemp
  have heq : Ioo a b ∩ Metric.ball t δ = {y | f y ≠ 0} ∩ (Ioo a b ∩ Metric.ball t δ) := by
    ext y; exact ⟨fun hy ↦ ⟨hpos_sub y hy, hy⟩, fun hy ↦ hy.2⟩
  exact hmeas.ne' (by rw [heq, hemp])

/-- Vanishing `bolzaObjective` forces continuous controls to vanish on `[0, T]` (`T > 0`). -/
theorem control_eq_zero_of_bolzaObjective_eq_zero {chi zeta T : ℝ} (hchi : 0 ≤ chi)
    (hzeta : 0 ≤ zeta) (hT : 0 < T) {c_star c : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hc_star : ContinuousOn c_star (Icc 0 T))
    (hc : ContinuousOn c (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (hJ : bolzaObjective c_star chi zeta T c u = 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  let L_val : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c t - c_star t‖ ^ 2 + ‖u t‖ ^ 2)
  have hL_cont : ContinuousOn L_val (Icc 0 T) :=
    continuousOn_const.mul ((continuousOn_const.mul ((hc.sub hc_star).norm.pow 2)).add
      (hu.norm.pow 2))
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, L_val t :=
    intervalIntegral.integral_nonneg hT.le fun t _ ↦ by dsimp only [L_val]; positivity
  have hterm_nn : 0 ≤ (chi / 2 : ℝ) * ‖c T - c_star T‖ ^ 2 := by positivity
  rw [bolzaObjective_apply] at hJ
  have hL0 := continuousOn_eq_zero_of_intervalIntegral_eq_zero hT hL_cont
    (fun s _ ↦ by dsimp only [L_val]; positivity) (by linarith)
  intro t ht
  have hval := hL0 t ht
  dsimp only [L_val] at hval
  have h1 : 0 ≤ zeta * ‖c t - c_star t‖ ^ 2 := by positivity
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- For strictly positive penalties `chi, zeta > 0`, `bolzaObjective = 0` iff `c = c_star` and
`u = 0` everywhere on `[0, T]`. -/
theorem bolzaObjective_eq_zero_iff {chi zeta T : ℝ} (hchi : 0 < chi) (hzeta : 0 < zeta)
    (hT : 0 < T) {c_star c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc_star : ContinuousOn c_star (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) :
    bolzaObjective c_star chi zeta T c u = 0 ↔
      ∀ t ∈ Icc 0 T, c t = c_star t ∧ u t = 0 := by
  constructor
  · intro hJ t ht
    refine ⟨?_, control_eq_zero_of_bolzaObjective_eq_zero hchi.le hzeta.le hT hc_star hc hu hJ t ht⟩
    let L_val : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (zeta * ‖c s - c_star s‖ ^ 2 + ‖u s‖ ^ 2)
    have hL_cont : ContinuousOn L_val (Icc 0 T) :=
      continuousOn_const.mul ((continuousOn_const.mul ((hc.sub hc_star).norm.pow 2)).add
        (hu.norm.pow 2))
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, L_val s :=
      intervalIntegral.integral_nonneg hT.le fun s _ ↦ by dsimp only [L_val]; positivity
    have hterm_nn : 0 ≤ (chi / 2 : ℝ) * ‖c T - c_star T‖ ^ 2 := by positivity
    rw [bolzaObjective_apply] at hJ
    have hval := continuousOn_eq_zero_of_intervalIntegral_eq_zero hT hL_cont
      (fun s _ ↦ by dsimp only [L_val]; positivity) (by linarith) t ht
    dsimp only [L_val] at hval
    have h2 : 0 ≤ ‖u t‖ ^ 2 := sq_nonneg _
    have hnorm : ‖c t - c_star t‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))
  · intro h
    rw [bolzaObjective_apply]
    have hT_eq : c T = c_star T := (h T (right_mem_Icc.mpr hT.le)).1
    have hint : ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (zeta * ‖c t - c_star t‖ ^ 2 + ‖u t‖ ^ 2) =
        ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT.le] at ht
      obtain ⟨hc_eq, hu_eq⟩ := h t ht
      simp [hc_eq, hu_eq]
    rw [hint, intervalIntegral.integral_zero, hT_eq, sub_self, norm_zero]
    ring

/-- Almost-everywhere vanishing of an interval-integrable control when `bolzaObjective` vanishes. -/
theorem control_ae_eq_zero_of_bolzaObjective_eq_zero {chi zeta T : ℝ} (hchi : 0 ≤ chi)
    (hzeta : 0 ≤ zeta) (hT : 0 ≤ T) {c_star c : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hint : IntervalIntegrable (fun t ↦ bolzaRunningCost c_star zeta t (c t) (u t)) volume 0 T)
    (hJ : bolzaObjective c_star chi zeta T c u = 0) :
    u =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
  have hL_nn : 0 ≤ ∫ t in (0 : ℝ)..T, bolzaRunningCost c_star zeta t (c t) (u t) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ bolzaRunningCost_nonneg hzeta c_star t (c t) (u t)
  have hterm_nn : 0 ≤ (chi / 2 : ℝ) * ‖c T - c_star T‖ ^ 2 := by positivity
  rw [bolzaObjective_apply] at hJ
  have hint_zero : ∫ t in (0 : ℝ)..T, bolzaRunningCost c_star zeta t (c t) (u t) = 0 := by
    simp only [bolzaRunningCost_apply] at hL_nn ⊢; linarith
  rw [intervalIntegral.integral_of_le hT] at hint_zero
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t ↦ bolzaRunningCost_nonneg hzeta c_star t (c t) (u t))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hint)).mp hint_zero
  filter_upwards [hae] with t ht
  rw [Pi.zero_apply, bolzaRunningCost_apply] at ht
  have h1 : 0 ≤ zeta * ‖c t - c_star t‖ ^ 2 := by positivity
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- A trajectory `c` solves `dc/dt = r(c, u, ε)` on `[0, T]` with initial condition `c 0 = c₀`. -/
def IsStateTrajectory
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (eps T : ℝ) (c₀ : EuclideanSpace ℝ (Fin n))
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  c 0 = c₀ ∧ ContinuousOn c (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt c (r (c t) (u t) eps) (Icc 0 T) t

lemma isStateTrajectory_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (eps T : ℝ) (c₀ : EuclideanSpace ℝ (Fin n))
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsStateTrajectory r eps T c₀ c u =
      (c 0 = c₀ ∧ ContinuousOn c (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt c (r (c t) (u t) eps) (Icc 0 T) t) := rfl

@[simp, grind =]
lemma isStateTrajectory_iff
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {eps T : ℝ} {c₀ : EuclideanSpace ℝ (Fin n)}
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsStateTrajectory r eps T c₀ c u ↔
      c 0 = c₀ ∧ ContinuousOn c (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt c (r (c t) (u t) eps) (Icc 0 T) t := Iff.rfl

/-- Zero trajectory/control satisfies `IsStateTrajectory` at `ε = 0, c₀ = 0` when `r 0 0 0 = 0`. -/
theorem isStateTrajectory_zero_of_equilibrium
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr0 : r 0 0 0 = 0) (T : ℝ) :
    IsStateTrajectory r 0 T 0 0 0 :=
  ⟨rfl, continuousOn_const, fun t _ ↦
    ((hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))).hasDerivWithinAt).congr_deriv
      (by simp [hr0])⟩

/-- Bridge from `IsStateTrajectory` to `Dynamics.IsPiecewiseAdmissibleProcess` on `[0, T]`. -/
theorem IsStateTrajectory.isPiecewiseAdmissibleProcess
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {eps T : ℝ} (hT : 0 ≤ T) {c₀ : EuclideanSpace ℝ (Fin n)}
    {c_star c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (zeta : ℝ) (htraj : IsStateTrajectory r eps T c₀ c u)
    (hr_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r p.1 p.2 eps) (Icc 0 T |>.image (fun t ↦ (c t, u t))))
    (hu_cont : ContinuousOn u (Icc 0 T)) (hc_star_cont : ContinuousOn c_star (Icc 0 T)) :
    Dynamics.IsPiecewiseAdmissibleProcess (fun _ x v ↦ r x v eps) (bolzaRunningCost c_star zeta)
      Set.univ 0 T c₀ c u := by
  obtain ⟨hc0, hc_cont, hc_deriv⟩ := htraj
  have hr_comp : ContinuousOn (fun t ↦ r (c t) (u t) eps) (Icc 0 T) :=
    hr_cont.comp (hc_cont.prodMk hu_cont) fun t ht ↦ ⟨t, ht, rfl⟩
  have hL_comp : ContinuousOn (fun t ↦ bolzaRunningCost c_star zeta t (c t) (u t)) (Icc 0 T) :=
    continuousOn_const.mul ((continuousOn_const.mul
      ((hc_cont.sub hc_star_cont).norm.pow 2)).add (hu_cont.norm.pow 2))
  refine ⟨hc0, hc_cont, fun _ _ ↦ Set.mem_univ _, hr_comp.intervalIntegrable_of_Icc hT,
    hL_comp.intervalIntegrable_of_Icc hT, ∅, fun t ht ↦
      (hc_deriv t (Ioo_subset_Icc_self ht.1)).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)⟩

/-- Uniqueness of the zero-cost minimizer at criticality `ε = 0` with `c₀ = c* = 0`. -/
theorem unique_minimizer_at_criticality
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {chi zeta T : ℝ} (hchi : 0 ≤ chi) (hzeta : 0 ≤ zeta) (hT : 0 < T)
    (hr0 : r 0 0 0 = 0) (hr_diff : ContDiffAt ℝ 1 (fun c ↦ r c 0 0) 0)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (htraj : IsStateTrajectory r 0 T 0 c u) (hu_cont : ContinuousOn u (Icc 0 T))
    (hopt : bolzaObjective (n := n) (m := m) (fun _ ↦ 0) chi zeta T c u ≤
      bolzaObjective (n := n) (m := m) (fun _ ↦ 0) chi zeta T 0 0) :
    bolzaObjective (n := n) (m := m) (fun _ ↦ 0) chi zeta T c u = 0 ∧
      (∀ t ∈ Icc 0 T, u t = 0) ∧ (∀ t ∈ Icc 0 T, c t = 0) := by
  have hJ_nn := bolzaObjective_nonneg hchi hzeta hT.le (fun _ ↦ 0) c u
  rw [bolzaObjective_zero] at hopt
  have hJ_zero : bolzaObjective (n := n) (m := m) (fun _ ↦ 0) chi zeta T c u = 0 :=
    le_antisymm hopt hJ_nn
  have hu_zero := control_eq_zero_of_bolzaObjective_eq_zero hchi hzeta hT continuousOn_const
    htraj.2.1 hu_cont hJ_zero
  refine ⟨hJ_zero, hu_zero, ?_⟩
  obtain ⟨K, s, hs_mem, hK_lip⟩ := hr_diff.exists_lipschitzOnWith
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hs_mem
  have hK_lip_ball := hK_lip.mono hρ_sub
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t ∈ Icc 0 T | c t ≠ 0}
  have hS_ne : S.Nonempty := by obtain ⟨t, ht, hct⟩ := hnot; exact ⟨t, ht, hct⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ Icc 0 T :=
    ⟨le_csInf hS_ne fun t ht ↦ ht.1.1, by
      obtain ⟨t₀, ht₀⟩ := hS_ne; exact (csInf_le hS_bdd ht₀).trans ht₀.1.2⟩
  have hct₁_zero : c t₁ = 0 := by
    rcases eq_or_lt_of_le ht₁_mem.1 with h0 | hpos
    · rw [← h0]; exact htraj.1
    · have hzero_left : ∀ t ∈ Ioo 0 t₁, c t = 0 := fun t ht ↦ by
        by_contra hct
        exact (not_lt_of_ge (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans ht₁_mem.2⟩, hct⟩)) ht.2
      have h_tend := ((htraj.2.1 t₁ ht₁_mem).mono
        (fun t (ht : t ∈ Ioo 0 t₁) ↦ ⟨ht.1.le, ht.2.le.trans ht₁_mem.2⟩)).mono_left
          (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hpos))
      exact tendsto_nhds_unique h_tend (tendsto_const_nhds.congr'
        ((eventually_of_mem (Ioo_mem_nhdsLT hpos) hzero_left).mono fun _ h ↦ h.symm))
  have ht₁_lt_T : t₁ < T := lt_of_le_of_ne ht₁_mem.2 fun hT_eq ↦ by
    obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := hS_ne
    exact ht₀_ne ((le_antisymm (ht₀_mem.2.trans_eq hT_eq.symm)
      (csInf_le hS_bdd ⟨ht₀_mem, ht₀_ne⟩)) ▸ hct₁_zero)
  have hball_nhds : ∀ᶠ t in 𝓝[Icc 0 T] t₁, c t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ :=
    (htraj.2.1 t₁ ht₁_mem) (by simpa only [hct₁_zero] using Metric.ball_mem_nhds (0 : _) hρ_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball_nhds
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hball_nhds
  let δ' : ℝ := min (δ / 2) ((T - t₁) / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ht₁_lt_T))
  have ht₁_sub : Icc t₁ (t₁ + δ') ⊆ Icc 0 T := fun t ht ↦
    ⟨ht₁_mem.1.trans ht.1, ht.2.trans (by linarith [min_le_right (δ / 2) ((T - t₁) / 2)])⟩
  have h_in_ball : ∀ t ∈ Ico t₁ (t₁ + δ'),
      c t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := fun t ht ↦ hδ_ball (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, min_le_left (δ / 2) ((T - t₁) / 2), hδ_pos])
      (ht₁_sub (Ico_subset_Icc_self ht))
  have hc_zero_seg : EqOn c 0 (Icc t₁ (t₁ + δ')) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ x ↦ r x 0 0)
      (s := fun _ ↦ Metric.ball 0 ρ) (K := K) (fun _ _ ↦ hK_lip_ball)
      (htraj.2.1.mono ht₁_sub) (fun t ht ↦ ?_) h_in_ball continuousOn_const
      (fun t _ ↦ ((hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))).hasDerivWithinAt).congr_deriv
        (by simp [hr0]))
      (fun _ _ ↦ Metric.mem_ball_self hρ_pos) hct₁_zero
    have ht_Icc := ht₁_sub (Ico_subset_Icc_self ht)
    rw [← hu_zero t ht_Icc]
    exact (htraj.2.2 t ht_Icc).mono_of_mem_nhdsWithin (mem_of_superset
      (Icc_mem_nhdsGE (ht.2.trans_le (by linarith [min_le_right (δ / 2) ((T - t₁) / 2)])))
      (Icc_subset_Icc_left ht_Icc.1))
  have hle_inf : t₁ + δ' ≤ t₁ := le_csInf hS_ne fun t ht ↦ by
    by_contra hlt
    exact ht.2 (hc_zero_seg ⟨csInf_le hS_bdd ht, (not_le.mp hlt).le⟩)
  linarith

end ProblemFormulation

/-! ### Section 2.1: Linearization, Spectral Setup, and Conjugate Biorthogonality Counterexample -/

section SpectralSetup

variable {n m : ℕ}

/-- Spatial Jacobian matrix `∂r/∂c` evaluated at `(c₀, u₀, eps₀)`. -/
noncomputable def jacobianAt
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) (eps₀ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm
    (fderiv ℝ (fun c ↦ r c u₀ eps₀) c₀ :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

lemma jacobianAt_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) (eps₀ : ℝ) :
    jacobianAt r c₀ u₀ eps₀ = Matrix.toEuclideanLin.symm
      (fderiv ℝ (fun c ↦ r c u₀ eps₀) c₀ :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := rfl

@[simp]
lemma jacobianAt_mulVec
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) (eps₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianAt r c₀ u₀ eps₀ *ᵥ WithLp.ofLp x =
      WithLp.ofLp (fderiv ℝ (fun c ↦ r c u₀ eps₀) c₀ x) := by
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦ L x)
    (Matrix.toEuclideanLin.apply_symm_apply
      (fderiv ℝ (fun c ↦ r c u₀ eps₀) c₀ :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
  simpa only [jacobianAt, Matrix.toLpLin_apply, ContinuousLinearMap.coe_coe] using
    congrArg WithLp.ofLp h

lemma adjoint_fderiv_state_eq_vecMul
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) (eps₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun c ↦ r c u₀ eps₀) c₀).adjoint y =
      WithLp.toLp 2 (WithLp.ofLp y ᵥ* jacobianAt r c₀ u₀ eps₀) := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hdot : ∀ a b : EuclideanSpace ℝ (Fin n), inner ℝ a b = WithLp.ofLp a ⬝ᵥ WithLp.ofLp b :=
    fun a b ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  rw [hdot, hdot, ← jacobianAt_mulVec, WithLp.ofLp_toLp,
    dotProduct_comm (jacobianAt r c₀ u₀ eps₀ *ᵥ WithLp.ofLp x), Matrix.dotProduct_mulVec,
    dotProduct_comm]

/-- Spatial Jacobian matrix `∂r/∂c` evaluated at the critical origin `(0, 0, 0)`. -/
noncomputable def jacobianAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := jacobianAt r 0 0 0

lemma jacobianAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    jacobianAtOrigin r = jacobianAt r 0 0 0 := rfl

/-- Control Jacobian `∂r/∂u` evaluated at the critical origin `(0, 0, 0)`. -/
noncomputable def controlJacobianAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun u ↦ r 0 u 0) 0

lemma controlJacobianAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    controlJacobianAtOrigin r = fderiv ℝ (fun u ↦ r 0 u 0) 0 := rfl

/-- Bifurcation-parameter partial derivative `∂r/∂ε` evaluated at `(0, 0, 0)`. -/
noncomputable def paramDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  deriv (fun eps ↦ r 0 0 eps) 0

lemma paramDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    paramDerivAtOrigin r = deriv (fun eps ↦ r 0 0 eps) 0 := rfl

/-- Second state Fréchet derivative `∂²r/∂c²` evaluated at `(0, 0, 0)`. -/
noncomputable def secondStateDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun c ↦ fderiv ℝ (fun c' ↦ r c' 0 0) c) 0

lemma secondStateDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    secondStateDerivAtOrigin r = fderiv ℝ (fun c ↦ fderiv ℝ (fun c' ↦ r c' 0 0) c) 0 := rfl

/-- Third state Fréchet derivative `∂³r/∂c³` at `(0, 0, 0)` evaluated on `(v₁, v₂, v₃)`. -/
noncomputable def thirdStateDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  iteratedFDeriv ℝ 3 (fun c ↦ r c 0 0) 0 ![v₁, v₂, v₃]

lemma thirdStateDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin n)) :
    thirdStateDerivAtOrigin r v₁ v₂ v₃ =
      iteratedFDeriv ℝ 3 (fun c ↦ r c 0 0) 0 ![v₁, v₂, v₃] := rfl

/-- Mixed parameter-state derivative `∂_ε ∂_c r` evaluated at `(0, 0, 0)`. -/
noncomputable def paramStateDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  deriv (fun eps ↦ fderiv ℝ (fun c ↦ r c 0 eps) 0) 0

lemma paramStateDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    paramStateDerivAtOrigin r = deriv (fun eps ↦ fderiv ℝ (fun c ↦ r c 0 eps) 0) 0 := rfl

/-- Derivative with respect to `ε` at `0` of the state Jacobian along `c_ss(ε)`. -/
noncomputable def crossingJacobianDeriv
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_ss : ℝ → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm
    ((deriv (fun eps ↦ fderiv ℝ (fun c ↦ r c 0 eps) (c_ss eps)) 0 :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

@[simp]
lemma crossingJacobianDeriv_mulVec
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c_ss : ℝ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    crossingJacobianDeriv r c_ss *ᵥ WithLp.ofLp x =
      WithLp.ofLp (deriv (fun eps ↦ fderiv ℝ (fun c ↦ r c 0 eps) (c_ss eps)) 0 x) := by
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦ L x)
    (Matrix.toEuclideanLin.apply_symm_apply
      ((deriv (fun eps ↦ fderiv ℝ (fun c ↦ r c 0 eps) (c_ss eps)) 0 :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
  simpa only [crossingJacobianDeriv, Matrix.toLpLin_apply, ContinuousLinearMap.coe_coe] using
    congrArg WithLp.ofLp h

/-- Complex diagonalization of a real matrix `A` with unit right eigenvectors `v k`, left
eigenvectors `w j`, eigenvalues `lam k`, and bilinear biorthogonality `w j ⬝ᵥ v k = δ_{jk}`. -/
def IsBiorthogonalEigenpairs (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (v w : Fin n → Fin n → ℂ) : Prop :=
  (∀ k : Fin n, ‖WithLp.toLp 2 (v k)‖ = 1) ∧
    (∀ j k : Fin n, w j ⬝ᵥ v k = if j = k then 1 else 0) ∧
    (∀ k : Fin n, A.map (algebraMap ℝ ℂ) *ᵥ v k = lam k • v k) ∧
    (∀ k : Fin n, w k ᵥ* A.map (algebraMap ℝ ℂ) = lam k • w k)

lemma isBiorthogonalEigenpairs_def (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (v w : Fin n → Fin n → ℂ) :
    IsBiorthogonalEigenpairs A lam v w =
      ((∀ k : Fin n, ‖WithLp.toLp 2 (v k)‖ = 1) ∧
        (∀ j k : Fin n, w j ⬝ᵥ v k = if j = k then 1 else 0) ∧
        (∀ k : Fin n, A.map (algebraMap ℝ ℂ) *ᵥ v k = lam k • v k) ∧
        (∀ k : Fin n, w k ᵥ* A.map (algebraMap ℝ ℂ) = lam k • w k)) := rfl

@[simp, grind =]
lemma isBiorthogonalEigenpairs_iff {A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℂ}
    {v w : Fin n → Fin n → ℂ} :
    IsBiorthogonalEigenpairs A lam v w ↔
      (∀ k : Fin n, ‖WithLp.toLp 2 (v k)‖ = 1) ∧
        (∀ j k : Fin n, w j ⬝ᵥ v k = if j = k then 1 else 0) ∧
        (∀ k : Fin n, A.map (algebraMap ℝ ℂ) *ᵥ v k = lam k • v k) ∧
        (∀ k : Fin n, w k ᵥ* A.map (algebraMap ℝ ℂ) = lam k • w k) := Iff.rfl

/-- Completeness of bilinearly biorthogonal right and left eigenbases. -/
theorem spectral_expansion_of_biorthogonal {v w : Fin n → Fin n → ℂ}
    (hbio : ∀ j k : Fin n, w j ⬝ᵥ v k = if j = k then 1 else 0) (x : Fin n → ℂ) :
    x = ∑ k : Fin n, (w k ⬝ᵥ x) • v k ∧ x = ∑ k : Fin n, (x ⬝ᵥ v k) • w k := by
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k ↦ v k i
  let W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i ↦ w j i
  have hWV : W * V = 1 := by
    ext j k
    simpa only [W, V, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, dotProduct] using
      hbio j k
  have hdet : IsUnit V.det := Matrix.isUnit_det_of_left_inverse hWV
  have hVW : V * W = 1 := by
    calc V * W = V * (W * (V * V⁻¹)) := by rw [Matrix.mul_nonsing_inv V hdet, Matrix.mul_one]
      _ = V * ((W * V) * V⁻¹) := by rw [Matrix.mul_assoc W V V⁻¹]
      _ = V * V⁻¹ := by rw [hWV, Matrix.one_mul]
      _ = 1 := Matrix.mul_nonsing_inv V hdet
  constructor
  · have hx := congrArg (· *ᵥ x) hVW
    rw [Matrix.one_mulVec] at hx
    ext i
    have hi := congrFun hx i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, V, W, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hi ⊢
    rw [← hi, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · have hx := congrArg (x ᵥ* ·) hVW
    rw [Matrix.vecMul_one] at hx
    ext j
    have hj := congrFun hx j
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, V, W, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul] at hj ⊢
    rw [← hj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

theorem dotProduct_eq_zero_of_ne_eigenvalue (A : Matrix (Fin n) (Fin n) ℂ)
    {lam mu : ℂ} {w v : Fin n → ℂ} (hne : lam ≠ mu)
    (hv : A *ᵥ v = mu • v) (hw : w ᵥ* A = lam • w) : w ⬝ᵥ v = 0 := by
  have h1 := (Matrix.dotProduct_mulVec w A v).symm
  rw [hw, hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
  exact (mul_eq_zero.mp (by linear_combination h1 : (lam - mu) * (w ⬝ᵥ v) = 0)).resolve_left
    (sub_ne_zero.mpr hne)

lemma mulVec_star_of_real_matrix (A : Matrix (Fin n) (Fin n) ℝ)
    {lam : ℂ} {v : Fin n → ℂ} (hv : A.map (algebraMap ℝ ℂ) *ᵥ v = lam • v) :
    A.map (algebraMap ℝ ℂ) *ᵥ star v = star lam • star v := by
  ext i
  have hi := congrArg star (congrFun hv i)
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, star_sum, star_mul', RCLike.star_def,
    Complex.conj_ofReal] using hi

theorem dotProduct_star_eq_zero_of_im_ne_zero (A : Matrix (Fin n) (Fin n) ℝ)
    {lam : ℂ} (him : lam.im ≠ 0) {w v : Fin n → ℂ}
    (hv : A.map (algebraMap ℝ ℂ) *ᵥ v = lam • v)
    (hw : w ᵥ* A.map (algebraMap ℝ ℂ) = lam • w) : w ⬝ᵥ star v = 0 := by
  have hne : lam ≠ star lam := fun heq ↦ by
    have h := congrArg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at h
    exact him (by linarith)
  exact dotProduct_eq_zero_of_ne_eigenvalue (A.map (algebraMap ℝ ℂ)) hne
    (mulVec_star_of_real_matrix A hv) hw

/-- Concrete $3 \times 3$ real Jacobian matrix with eigenvalues $0$ and $-1 \pm i$. -/
def eq50CounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, -1, -1; 0, 1, -1]

/-- Concrete $3$-state pitchfork control system with critical Jacobian
`eq50CounterexampleMatrix`. -/
noncomputable def eq50CounterexampleVecField (c : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) (eps : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[eps * c 0 - (c 0) ^ 3 + u 0, -c 1 - c 2, c 1 - c 2]

private lemma hasFDerivAt_eq50CounterexampleVecField (c₀ : EuclideanSpace ℝ (Fin 3))
    (u₀ : EuclideanSpace ℝ (Fin 1)) (eps₀ : ℝ) :
    HasFDerivAt (fun c ↦ eq50CounterexampleVecField c u₀ eps₀)
      (Matrix.toEuclideanLin
        !![eps₀ - 3 * (c₀ 0) ^ 2, 0, 0; 0, -1, -1; 0, 1, -1]).toContinuousLinearMap c₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin !![eps₀, 0, 0; 0, -1, -1; 0, 1, -1]).toContinuousLinearMap
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ e₀
  have hcoord0 : ∀ c : EuclideanSpace ℝ (Fin 3), coord0 c = c 0 := fun c ↦ by
    simp [coord0, e₀, PiLp.inner_apply, Fin.sum_univ_three]
  have heq : (fun c ↦ eq50CounterexampleVecField c u₀ eps₀) =
      fun c ↦ A c + u₀ 0 • e₀ - (coord0 c) ^ 3 • e₀ := by
    ext c i; rw [hcoord0]
    fin_cases i <;>
      simp [eq50CounterexampleVecField, A, e₀, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_three] <;> ring
  rw [heq]
  have hc3 : HasFDerivAt (fun c ↦ (coord0 c) ^ 3 • e₀)
      (((3 * (c₀ 0) ^ 2) • coord0).smulRight e₀) c₀ := by
    have hpow : HasFDerivAt (fun c ↦ (coord0 c) ^ 3) ((3 * (c₀ 0) ^ 2) • coord0) c₀ :=
      (coord0.hasFDerivAt.pow 3).congr_fderiv (by
        ext x
        rw [smul_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
          hcoord0])
    exact hpow.smul_const e₀
  refine ((A.hasFDerivAt.add_const (u₀ 0 • e₀)).sub hc3).congr_fderiv ?_
  ext x i
  fin_cases i <;>
    simp [A, coord0, hcoord0, e₀, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]; ring

theorem jacobianAtOrigin_eq50CounterexampleVecField :
    jacobianAtOrigin eq50CounterexampleVecField = eq50CounterexampleMatrix := by
  have hf := (hasFDerivAt_eq50CounterexampleVecField 0 0 0).fderiv
  ext i j
  simp only [jacobianAtOrigin, jacobianAt, hf, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero]
  have hlin : ((Matrix.toEuclideanLin
      !![(0 : ℝ), 0, 0; 0, -1, -1; 0, 1, -1]).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toEuclideanLin !![0, 0, 0; 0, -1, -1; 0, 1, -1] := rfl
  rw [hlin, Matrix.toEuclideanLin.symm_apply_apply]
  rfl

theorem eq50Counterexample_biorthogonal :
    let lam : Fin 3 → ℂ := ![0, -1 + Complex.I, -1 - Complex.I]
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let v : Fin 3 → Fin 3 → ℂ :=
      ![![1, 0, 0], ![0, 1 / s2, -Complex.I / s2], ![0, 1 / s2, Complex.I / s2]]
    let w : Fin 3 → Fin 3 → ℂ :=
      ![![1, 0, 0], ![0, 1 / s2, Complex.I / s2], ![0, 1 / s2, -Complex.I / s2]]
    IsBiorthogonalEigenpairs eq50CounterexampleMatrix lam v w := by
  intro lam s2 v w
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_inv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [hs2_ne]; exact hs2_sq.symm
  have hs2_half : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [hs2_sq]
  let rC : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have h1s : (1 : ℂ) / s2 = rC := by
    dsimp only [rC, s2]
    rw [one_div, ← Complex.ofReal_inv, hs2_inv]
  have hIs : Complex.I / s2 = rC * Complex.I := by
    rw [div_eq_mul_inv, mul_comm, ← one_div, h1s]
  have hnIs : -Complex.I / s2 = -(rC * Complex.I) := by
    rw [neg_div, hIs]
  have hr2 : rC ^ 2 = 1 / 2 := by
    dsimp only [rC]
    rw [sq, ← Complex.ofReal_mul, hs2_half]
    push_cast; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; rw [EuclideanSpace.norm_eq]; fin_cases k
    · simp [v, Fin.sum_univ_three]
    · simp [v, Fin.sum_univ_three, s2, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        hs2_sq]; norm_num
    · simp [v, Fin.sum_univ_three, s2, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        hs2_sq]; norm_num
  · intro j k
    fin_cases j <;> fin_cases k <;>
      (dsimp only [w, v, dotProduct]; rw [Fin.sum_univ_three];
        simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
          Fin.reduceEq, ↓reduceIte, h1s, hIs, hnIs])
    all_goals ring_nf
    all_goals (rw [hr2, Complex.I_sq]; ring)
  · intro k
    fin_cases k <;> ext i <;> fin_cases i <;>
      (dsimp only [eq50CounterexampleMatrix, Matrix.mulVec, dotProduct, lam, v];
        rw [Fin.sum_univ_three];
        simp only [Matrix.map_apply, Matrix.of_apply, Complex.coe_algebraMap, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
          Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, h1s, hIs, hnIs])
    all_goals ring_nf
    all_goals (rw [Complex.I_sq]; ring)
  · intro k
    fin_cases k <;> ext i <;> fin_cases i <;>
      (dsimp only [eq50CounterexampleMatrix, Matrix.vecMul, dotProduct, lam, w];
        rw [Fin.sum_univ_three];
        simp only [Matrix.map_apply, Matrix.of_apply, Complex.coe_algebraMap, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
          Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, h1s, hIs, hnIs])
    all_goals ring_nf
    all_goals (rw [Complex.I_sq]; ring)

/-- Formal counterexample showing conjugate biorthogonality `w_m ⬝ᵥ star v_n = δ_{mn}` is
impossible on `eq50CounterexampleMatrix`. -/
theorem eq50_erratum_no_conjugate_biorthogonal :
    (∀ (v w : Fin 3 → Fin 3 → ℂ) (lam : Fin 3 → ℂ),
      lam 1 = -1 + Complex.I →
      eq50CounterexampleMatrix.map (algebraMap ℝ ℂ) *ᵥ v 1 = lam 1 • v 1 →
      w 1 ᵥ* eq50CounterexampleMatrix.map (algebraMap ℝ ℂ) = lam 1 • w 1 →
      w 1 ⬝ᵥ star (v 1) = 0) ∧
    ¬ ∃ (v w : Fin 3 → Fin 3 → ℂ) (lam : Fin 3 → ℂ),
      lam 1 = -1 + Complex.I ∧
      (∀ k, eq50CounterexampleMatrix.map (algebraMap ℝ ℂ) *ᵥ v k = lam k • v k) ∧
      (∀ k, w k ᵥ* eq50CounterexampleMatrix.map (algebraMap ℝ ℂ) = lam k • w k) ∧
      (∀ j k, w j ⬝ᵥ star (v k) = if j = k then 1 else 0) := by
  have him : (-1 + Complex.I : ℂ).im ≠ 0 := by simp
  refine ⟨fun v w lam hlam hv hw ↦ dotProduct_star_eq_zero_of_im_ne_zero eq50CounterexampleMatrix
    him (hlam ▸ hv) (hlam ▸ hw), ?_⟩
  rintro ⟨v, w, lam, hlam, hv, hw, hconj⟩
  have hzero := dotProduct_star_eq_zero_of_im_ne_zero eq50CounterexampleMatrix him
    (hlam ▸ hv 1) (hlam ▸ hw 1)
  have hone := hconj 1 1
  simp only [↓reduceIte] at hone
  rw [hzero] at hone
  exact zero_ne_one hone

end SpectralSetup

end Papers.arxiv_2607_16188
