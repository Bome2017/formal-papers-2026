module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.LagrangeDAlembertFlow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Time-Dependent Parametric Reduction and Linearly Damped Harmonic Oscillator

Reformulation of time-dependent forced Hamiltonian flows as parametric Lagrange-d'Alembert maps
with initial time treated as a one-dimensional parameter, together with the exact analytical flow,
phase-space contraction law, non-symplecticity, parametric Lagrange-d'Alembert membership, training
and evaluation grids, and benchmark trajectory/Hamiltonian error functionals for the linearly
damped harmonic oscillator.

## Main declarations

- **Time-dependent parametric reduction**: `scalarToConfig1`, `contDiff_scalarToConfig1`,
  `timeShiftedParamHam`, `timeShiftedParamForce`, `timeParamOpenSet`, `isOpen_timeParamOpenSet`,
  `timeParamOpenSet_nonempty`, `isRegularParamForcedHamiltonianSystem_timeShifted`,
  `timeShiftedFlow_mem_paramLagrangeDAlembertMapSet`,
  `lagrangeDAlembertFlow_eq_paramFlow_timeShifted`,
  `isRegularParamForcedHamiltonianSystem_timeShifted_univ`,
  `lagrangeDAlembertFlow_eq_paramFlow_timeShifted_univ`.
- **Linearly damped harmonic oscillator and error functionals**: `dampedOscHam`,
  `contDiff_dampedOscHam`, `fiberDeriv_dampedOscHam`, `dampedOscForce`, `contDiff_dampedOscForce`,
  `vecField_dampedOsc_eq`, `dampedOscFreq`, `dampedOscFreq_pos`, `dampedOscFreq_sq_add`,
  `dampedOscExactSol`, `hasDerivAt_dampedOscExactSol`, `isRegularForcedHamiltonianSystem_dampedOsc`,
  `lagrangeDAlembertFlow_dampedOsc_eq`, `dampedOscExactSol_add`,
  `dampedOscFlow_mem_lagrangeDAlembertMapSet`, `stdSymplecticForm_fderiv_dampedOscExactSol`,
  `not_symplectic_dampedOscExactSol`, `dampedOscParamFlow_mem_paramLagrangeDAlembertMapSet`,
  `trainGridPoint`, `trainGridPoint_mem_unitSquare`, `testGridPoint`,
  `trainGridPoint_ne_testGridPoint`, `avgTrajError`, `avgTrajError_nonneg`,
  `avgTrajError_eq_zero_iff`, `avgHamError`, `avgHamError_nonneg`, `avgHamError_eq_zero_iff`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- Section 5.1 (`\label{sec: Time-dependent systems}`, Eq. 5.1): `scalarToConfig1`,
  `timeShiftedParamHam`, `timeShiftedParamForce`, `timeParamOpenSet`, `timeParamOpenSet_nonempty`,
  `isRegularParamForcedHamiltonianSystem_timeShifted`,
  `timeShiftedFlow_mem_paramLagrangeDAlembertMapSet`,
  `lagrangeDAlembertFlow_eq_paramFlow_timeShifted`,
  `isRegularParamForcedHamiltonianSystem_timeShifted_univ`,
  `lagrangeDAlembertFlow_eq_paramFlow_timeShifted_univ`.
- Section 6.1:
  `dampedOscHam`, `dampedOscForce`, `dampedOscFreq`, `dampedOscExactSol`,
  `hasDerivAt_dampedOscExactSol`, `isRegularForcedHamiltonianSystem_dampedOsc`,
  `lagrangeDAlembertFlow_dampedOsc_eq`, `dampedOscFlow_mem_lagrangeDAlembertMapSet`,
  `stdSymplecticForm_fderiv_dampedOscExactSol`, `not_symplectic_dampedOscExactSol`,
  `dampedOscParamFlow_mem_paramLagrangeDAlembertMapSet`, `trainGridPoint`, `testGridPoint`,
  `trainGridPoint_ne_testGridPoint`, `avgTrajError`, `avgHamError`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2608_19688

/-! ### 1. Time-Dependent Systems as Parametric Lagrange-d'Alembert Maps -/

section TimeDependentReduction

private def coord0CLM : ConfigSpace 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap

@[simp] private lemma coord0CLM_apply (u : ConfigSpace 1) : coord0CLM u = u 0 := by rfl

private lemma contDiff_coord0 {s : ℕ∞ω} : ContDiff ℝ s (fun u : ConfigSpace 1 ↦ u 0) :=
  coord0CLM.contDiff

private lemma continuous_coord0 : Continuous (fun u : ConfigSpace 1 ↦ u 0) :=
  coord0CLM.continuous

private lemma config1_ext {u v : ConfigSpace 1} (h : u 0 = v 0) : u = v := by
  ext i; rw [Fin.eq_zero i]; exact h

private lemma phase1_ext {z w : PhaseSpace 1} (h1 : z.1 0 = w.1 0) (h2 : z.2 0 = w.2 0) :
    z = w :=
  Prod.ext (config1_ext h1) (config1_ext h2)

private lemma hasDerivAt_add_const_real (t c : ℝ) : HasDerivAt (fun τ : ℝ ↦ τ + c) 1 t :=
  ((hasDerivAt_id t).add_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_sub_const_real (t c : ℝ) : HasDerivAt (fun τ : ℝ ↦ τ - c) 1 t :=
  ((hasDerivAt_id t).sub_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Canonical embedding of a real scalar `s : ℝ` into one-dimensional `ConfigSpace 1`. -/
def scalarToConfig1 (s : ℝ) : ConfigSpace 1 :=
  WithLp.toLp 2 ![s]

theorem scalarToConfig1_def (s : ℝ) : scalarToConfig1 s = WithLp.toLp 2 ![s] := by rfl

@[simp, grind =] theorem scalarToConfig1_apply_zero (s : ℝ) : scalarToConfig1 s 0 = s := by rfl

@[simp] theorem scalarToConfig1_zero : scalarToConfig1 0 = 0 := config1_ext rfl

@[simp] theorem scalarToConfig1_coord (u : ConfigSpace 1) : scalarToConfig1 (u 0) = u :=
  config1_ext rfl

/-- Additivity of `scalarToConfig1`. -/
theorem scalarToConfig1_add (a b : ℝ) :
    scalarToConfig1 (a + b) = scalarToConfig1 a + scalarToConfig1 b := config1_ext rfl

/-- Subtraction compatibility of `scalarToConfig1`. -/
theorem scalarToConfig1_sub (a b : ℝ) :
    scalarToConfig1 (a - b) = scalarToConfig1 a - scalarToConfig1 b := config1_ext rfl

private def scalarToConfig1CLM : ℝ →L[ℝ] ConfigSpace 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (scalarToConfig1 1)

@[simp] private lemma scalarToConfig1CLM_apply (s : ℝ) :
    scalarToConfig1CLM s = scalarToConfig1 s :=
  config1_ext (by simp [scalarToConfig1CLM])

/-- The scalar-to-`ConfigSpace 1` embedding is smooth of every order. -/
theorem contDiff_scalarToConfig1 {s : ℕ∞ω} : ContDiff ℝ s scalarToConfig1 := by
  have heq : scalarToConfig1 = ⇑scalarToConfig1CLM :=
    funext fun r ↦ (scalarToConfig1CLM_apply r).symm
  rw [heq]; exact scalarToConfig1CLM.contDiff

private lemma hasDerivAt_scalarToConfig1 {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ scalarToConfig1 (f τ)) (scalarToConfig1 f') t := by
  have hd := scalarToConfig1CLM.hasFDerivAt.comp_hasDerivAt t hf
  rw [scalarToConfig1CLM_apply] at hd
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (scalarToConfig1CLM_apply (f τ)).symm)

/-- Time-shifted parametric Hamiltonian `(z, τ, μ) ↦ H(z, τ + μ₀)` treating initial time as a
one-dimensional parameter. -/
def timeShiftedParamHam {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (x : PhaseSpace n × ℝ × ConfigSpace 1) : ℝ :=
  H (x.1, x.2.1 + x.2.2 0)

theorem timeShiftedParamHam_def {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (x : PhaseSpace n × ℝ × ConfigSpace 1) :
    timeShiftedParamHam H x = H (x.1, x.2.1 + x.2.2 0) := by rfl

@[simp, grind =] theorem timeShiftedParamHam_apply {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (z : PhaseSpace n) (τ : ℝ) (μ : ConfigSpace 1) :
    timeShiftedParamHam H (z, τ, μ) = H (z, τ + μ 0) := by rfl

/-- Time-shifted parametric force `(z, τ, μ) ↦ f(z, τ + μ₀)` treating initial time as a
one-dimensional parameter. -/
def timeShiftedParamForce {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (x : PhaseSpace n × ℝ × ConfigSpace 1) : ConfigSpace n :=
  f (x.1, x.2.1 + x.2.2 0)

theorem timeShiftedParamForce_def {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (x : PhaseSpace n × ℝ × ConfigSpace 1) :
    timeShiftedParamForce f x = f (x.1, x.2.1 + x.2.2 0) := by rfl

@[simp, grind =] theorem timeShiftedParamForce_apply {n : ℕ}
    (f : PhaseSpace n × ℝ → ConfigSpace n) (z : PhaseSpace n) (τ : ℝ) (μ : ConfigSpace 1) :
    timeShiftedParamForce f (z, τ, μ) = f (z, τ + μ 0) := by rfl

/-- Open parameter domain `{ μ ∈ ℝ¹ | 0 < μ₀ < T - Δt }` of admissible initial times for step
size `Δt` within horizon `[0, T]`. -/
def timeParamOpenSet (T Δt : ℝ) : Set (ConfigSpace 1) :=
  { μ | 0 < μ 0 ∧ μ 0 < T - Δt }

theorem timeParamOpenSet_def (T Δt : ℝ) :
    timeParamOpenSet T Δt = { μ | 0 < μ 0 ∧ μ 0 < T - Δt } := by rfl

@[simp, grind =] theorem mem_timeParamOpenSet {T Δt : ℝ} {μ : ConfigSpace 1} :
    μ ∈ timeParamOpenSet T Δt ↔ 0 < μ 0 ∧ μ 0 < T - Δt := by rfl

/-- The parameter set `timeParamOpenSet T Δt` is open in `ConfigSpace 1`. -/
theorem isOpen_timeParamOpenSet (T Δt : ℝ) : IsOpen (timeParamOpenSet T Δt) :=
  (isOpen_lt continuous_const continuous_coord0).inter
    (isOpen_lt continuous_coord0 continuous_const)

/-- Whenever `Δt < T`, `timeParamOpenSet T Δt` is nonempty (witnessed by `(T - Δt) / 2`). -/
theorem timeParamOpenSet_nonempty {T Δt : ℝ} (hΔt_lt : Δt < T) :
    (timeParamOpenSet T Δt).Nonempty :=
  ⟨scalarToConfig1 ((T - Δt) / 2), by
    rw [mem_timeParamOpenSet, scalarToConfig1_apply_zero]; constructor <;> linarith⟩

private lemma contDiff_timeShiftMap {n : ℕ} {s : ℕ∞ω} :
    ContDiff ℝ s (fun x : PhaseSpace n × ℝ × ConfigSpace 1 ↦ (x.1, x.2.1 + x.2.2 0)) :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).add
    (contDiff_coord0.comp (contDiff_snd.comp contDiff_snd)))

/-- Any regular time-dependent forced Hamiltonian system on `[0, T]` induces a nonempty open
parameter domain and a regular parametric forced Hamiltonian system on
`[0, Δt] × timeParamOpenSet T Δt` for `0 < Δt < T`. -/
theorem isRegularParamForcedHamiltonianSystem_timeShifted {n r : ℕ} {T Δt : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f) (hΔt_pos : 0 < Δt) (hΔt_lt : Δt < T) :
    (timeParamOpenSet T Δt).Nonempty ∧
      IsRegularParamForcedHamiltonianSystem r Δt (timeParamOpenSet T Δt)
        (timeShiftedParamHam H) (timeShiftedParamForce f) := by
  refine ⟨timeParamOpenSet_nonempty hΔt_lt, ?_⟩
  have hmaps : Set.MapsTo (fun x : PhaseSpace n × ℝ × ConfigSpace 1 ↦ (x.1, x.2.1 + x.2.2 0))
      (Set.univ ×ˢ (Set.Icc 0 Δt ×ˢ timeParamOpenSet T Δt)) (Set.univ ×ˢ Set.Icc 0 T) := by
    rintro ⟨_, τ, μ⟩ ⟨_, ⟨hτ0, hτ1⟩, hμ0, hμ1⟩; exact ⟨trivial, by linarith, by linarith⟩
  refine ⟨hΔt_pos, isOpen_timeParamOpenSet T Δt,
    hsys.2.1.comp contDiff_timeShiftMap.contDiffOn hmaps,
    hsys.2.2.1.comp contDiff_timeShiftMap.contDiffOn hmaps,
    fun τ hτ μ hμ ↦ hsys.2.2.2.1 (τ + μ 0) ⟨by linarith [hτ.1, hμ.1], by linarith [hτ.2, hμ.2]⟩,
    fun z₀ μ hμ τ₀ hτ₀ ↦ ?_⟩
  have ht₀ : τ₀ + μ 0 ∈ Set.Icc 0 T := ⟨by linarith [hτ₀.1, hμ.1], by linarith [hτ₀.2, hμ.2]⟩
  obtain ⟨γ, hγ_cont, hγ_init, hγ_deriv⟩ := hsys.2.2.2.2 z₀ (τ₀ + μ 0) ht₀
  have hshift : Set.MapsTo (fun τ : ℝ ↦ τ + μ 0) (Set.Icc 0 Δt) (Set.Icc 0 T) :=
    fun τ hτ ↦ ⟨by linarith [hτ.1, hμ.1], by linarith [hτ.2, hμ.2]⟩
  refine ⟨fun τ ↦ γ (τ + μ 0),
    hγ_cont.comp (continuous_id.add continuous_const).continuousOn hshift, hγ_init, fun τ hτ ↦ ?_⟩
  have h1 := (hγ_deriv (τ + μ 0) (hshift hτ)).scomp τ
    (hasDerivAt_add_const_real τ (μ 0)).hasDerivWithinAt hshift
  rw [one_smul] at h1; exact h1

/-- The time-shifted parametric flow at step `Δt` belongs to `ParamLagrangeDAlembertMapSet` on the
nonempty open parameter domain `timeParamOpenSet T Δt` whenever `0 < Δt < T`. -/
theorem timeShiftedFlow_mem_paramLagrangeDAlembertMapSet {n r : ℕ} {T Δt : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f) (hΔt_pos : 0 < Δt) (hΔt_lt : Δt < T) :
    (timeParamOpenSet T Δt).Nonempty ∧
      paramLagrangeDAlembertFlow Δt (timeShiftedParamHam H) (timeShiftedParamForce f) Δt 0 ∈
        ParamLagrangeDAlembertMapSet n 1 r (timeParamOpenSet T Δt) := by
  obtain ⟨hne, hpsys⟩ := isRegularParamForcedHamiltonianSystem_timeShifted hsys hΔt_pos hΔt_lt
  exact ⟨hne, paramLagrangeDAlembertFlow_mem_mapSet hpsys⟩

/-- Exact equality `F_{t + Δt, t}(z) = F̃_{Δt, 0}(z, t)` between the non-autonomous flow over
`[t, t + Δt]` and the time-shifted parametric Lagrange-d'Alembert flow at parameter `t`. -/
theorem lagrangeDAlembertFlow_eq_paramFlow_timeShifted {n r : ℕ} {T Δt t : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f) (hΔt_pos : 0 < Δt)
    (ht : t ∈ Set.Ioo 0 (T - Δt)) (z : PhaseSpace n) :
    lagrangeDAlembertFlow T H f (t + Δt) t z =
      paramLagrangeDAlembertFlow Δt (timeShiftedParamHam H) (timeShiftedParamForce f) Δt 0
        (z, scalarToConfig1 t) := by
  have hΔt_lt : Δt < T := by linarith [ht.1, ht.2]
  have hpsys := (isRegularParamForcedHamiltonianSystem_timeShifted hsys hΔt_pos hΔt_lt).2
  have ht_mem : t ∈ Set.Icc 0 T := ⟨ht.1.le, by linarith [ht.2]⟩
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ τ + t) (Set.Icc 0 Δt) (Set.Icc 0 T) :=
    fun τ hτ ↦ ⟨by linarith [hτ.1, ht.1], by linarith [hτ.2, ht.2]⟩
  let γ : ℝ → PhaseSpace n := fun τ ↦ lagrangeDAlembertFlow T H f (τ + t) t z
  have hγ_cont : ContinuousOn γ (Set.Icc 0 Δt) :=
    (continuousOn_odeTimeFlow hsys.isRegularGlobalOde ht_mem z).comp
      (continuous_id.add continuous_const).continuousOn hmaps
  have hγ_init : γ 0 = z := by simp [γ, lagrangeDAlembertFlow_self T H f ht_mem z]
  have hγ_deriv : ∀ τ ∈ Set.Icc 0 Δt, HasDerivWithinAt γ
      (paramForcedHamiltonianVecField (timeShiftedParamHam H) (timeShiftedParamForce f)
        (γ τ) τ (scalarToConfig1 t)) (Set.Icc 0 Δt) τ := fun τ hτ ↦ by
    have hd := (hasDerivWithinAt_lagrangeDAlembertFlow hsys ht_mem z
      (t := τ + t) (hmaps hτ)).scomp τ (hasDerivAt_add_const_real τ t).hasDerivWithinAt hmaps
    rw [one_smul] at hd; exact hd
  have heq := paramLagrangeDAlembertFlow_eq_of_traj hpsys
    (Set.left_mem_Icc.mpr hΔt_pos.le) (x := (z, scalarToConfig1 t)) ht hγ_cont hγ_init
    hγ_deriv Δt (Set.right_mem_Icc.mpr hΔt_pos.le)
  simpa only [γ, add_comm Δt t] using heq.symm

/-- Global-time regularity of `timeShiftedParamHam` and `timeShiftedParamForce` over all
parameters `Set.univ : Set (ConfigSpace 1)` when `(H, f)` is globally regular on `ℝ`. -/
theorem isRegularParamForcedHamiltonianSystem_timeShifted_univ {n r : ℕ} {Δt : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n} (hΔt : 0 < Δt)
    (hH : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H) (hf : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f)
    (hfib : ∀ t : ℝ, IsCrDiffeomorph (r + 1) (fiberDeriv H t))
    (htraj : ∀ (z₀ : PhaseSpace n) (t₀ : ℝ), ∃ γ : ℝ → PhaseSpace n,
      γ t₀ = z₀ ∧ ∀ t : ℝ, HasDerivAt γ (forcedHamiltonianVecField H f (γ t) t) t) :
    IsRegularParamForcedHamiltonianSystem r Δt Set.univ
      (timeShiftedParamHam H) (timeShiftedParamForce f) := by
  refine ⟨hΔt, isOpen_univ, (hH.comp contDiff_timeShiftMap).contDiffOn,
    (hf.comp contDiff_timeShiftMap).contDiffOn, fun τ _ μ _ ↦ hfib (τ + μ 0),
    fun z₀ μ _ τ₀ _ ↦ ?_⟩
  obtain ⟨γ, hγ_init, hγ_deriv⟩ := htraj z₀ (τ₀ + μ 0)
  have hcont : Continuous (fun τ : ℝ ↦ γ (τ + μ 0)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hγ_deriv s).continuousAt).comp
      (continuous_id.add continuous_const)
  refine ⟨fun τ ↦ γ (τ + μ 0), hcont.continuousOn, hγ_init, fun τ _ ↦ ?_⟩
  have hd := (hγ_deriv (τ + μ 0)).scomp τ (hasDerivAt_add_const_real τ (μ 0))
  rw [one_smul] at hd; exact hd.hasDerivWithinAt

/-- Global-time equality `F_{t + Δt, t}(z) = F̃_{Δt, 0}(z, t)` across the entire closed interval
`t ∈ [0, T - Δt]` when `(H, f)` is globally regular on `ℝ`. -/
theorem lagrangeDAlembertFlow_eq_paramFlow_timeShifted_univ {n r : ℕ} {T Δt t : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hΔt : 0 < Δt) (hΔt_le : Δt ≤ T)
    (hH : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H) (hf : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f)
    (hfib : ∀ s : ℝ, IsCrDiffeomorph (r + 1) (fiberDeriv H s))
    (htraj : ∀ (z₀ : PhaseSpace n) (t₀ : ℝ), ∃ γ : ℝ → PhaseSpace n,
      γ t₀ = z₀ ∧ ∀ s : ℝ, HasDerivAt γ (forcedHamiltonianVecField H f (γ s) s) s)
    (ht : t ∈ Set.Icc 0 (T - Δt)) (z : PhaseSpace n) :
    lagrangeDAlembertFlow T H f (t + Δt) t z =
      paramLagrangeDAlembertFlow Δt (timeShiftedParamHam H) (timeShiftedParamForce f) Δt 0
        (z, scalarToConfig1 t) := by
  have hT : 0 < T := lt_of_lt_of_le hΔt hΔt_le
  have hsys : IsRegularForcedHamiltonianSystem r T H f := by
    refine ⟨hT, hH.contDiffOn, hf.contDiffOn, fun s _ ↦ hfib s, fun z₀ t₀ _ ↦ ?_⟩
    obtain ⟨γ, hi, hd⟩ := htraj z₀ t₀
    exact ⟨γ, (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn,
      hi, fun s _ ↦ (hd s).hasDerivWithinAt⟩
  have hpsys := isRegularParamForcedHamiltonianSystem_timeShifted_univ hΔt hH hf hfib htraj
  obtain ⟨γ, hi, hd⟩ := htraj z t
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
  have h1 := lagrangeDAlembertFlow_eq_of_traj hsys ⟨ht.1, by linarith [ht.2]⟩ hcont.continuousOn
    hi (fun s _ ↦ (hd s).hasDerivWithinAt) (t + Δt) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 := paramLagrangeDAlembertFlow_eq_of_traj hpsys (Set.left_mem_Icc.mpr hΔt.le)
    (x := (z, scalarToConfig1 t)) (Set.mem_univ _) (γ := fun τ ↦ γ (τ + t))
    (hcont.comp (continuous_id.add continuous_const)).continuousOn (by simpa using hi)
    (fun τ _ ↦ by
      have hc := (hd (τ + t)).scomp τ (hasDerivAt_add_const_real τ t)
      rw [one_smul] at hc; exact hc.hasDerivWithinAt)
    Δt (Set.right_mem_Icc.mpr hΔt.le)
  rw [h1, h2, add_comm t Δt]

end TimeDependentReduction

/-! ### 2. Linearly Damped Harmonic Oscillator and Benchmark Error Functionals -/

section DampedHarmonicOscillator

private lemma norm_sq_config1 (u : ConfigSpace 1) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2]

private lemma half_coord0_sq_eq_norm_sq :
    (fun u : ConfigSpace 1 ↦ (1 / 2 : ℝ) * (u 0) ^ 2) =
      fun u : ConfigSpace 1 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  funext u; rw [norm_sq_config1]

private lemma diffAt_half_coord0_sq (u : ConfigSpace 1) :
    DifferentiableAt ℝ (fun y : ConfigSpace 1 ↦ (1 / 2 : ℝ) * (y 0) ^ 2) u :=
  (contDiff_const.mul ((contDiff_coord0 (s := 1)).pow 2)).differentiable one_ne_zero u

private lemma gradVec_half_coord0_sq (u : ConfigSpace 1) :
    gradVec (fun y : ConfigSpace 1 ↦ (1 / 2 : ℝ) * (y 0) ^ 2) u = u := by
  rw [half_coord0_sq_eq_norm_sq]; exact gradVec_half_norm_sq u

/-- Hamiltonian `H(q, p) = (1 / 2) p² + (1 / 2) q²` of the unit-frequency harmonic oscillator. -/
def dampedOscHam (x : PhaseSpace 1 × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x.1.2 0) ^ 2 + (1 / 2 : ℝ) * (x.1.1 0) ^ 2

theorem dampedOscHam_def (x : PhaseSpace 1 × ℝ) :
    dampedOscHam x = (1 / 2 : ℝ) * (x.1.2 0) ^ 2 + (1 / 2 : ℝ) * (x.1.1 0) ^ 2 := by rfl

@[simp, grind =] theorem dampedOscHam_apply (z : PhaseSpace 1) (t : ℝ) :
    dampedOscHam (z, t) = (1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (z.1 0) ^ 2 := by rfl

/-- Linear viscous damping force `f(q, p) = -ν p` with friction coefficient `ν`. -/
def dampedOscForce (ν : ℝ) (x : PhaseSpace 1 × ℝ) : ConfigSpace 1 :=
  scalarToConfig1 (-ν * x.1.2 0)

theorem dampedOscForce_def (ν : ℝ) (x : PhaseSpace 1 × ℝ) :
    dampedOscForce ν x = scalarToConfig1 (-ν * x.1.2 0) := by rfl

@[simp, grind =] theorem dampedOscForce_apply (ν : ℝ) (z : PhaseSpace 1) (t : ℝ) :
    dampedOscForce ν (z, t) = scalarToConfig1 (-ν * z.2 0) := by rfl

/-- Underdamped natural angular frequency `ω = (1 / 2) * √(4 - ν²)`. -/
def dampedOscFreq (ν : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (4 - ν ^ 2)

theorem dampedOscFreq_def (ν : ℝ) :
    dampedOscFreq ν = (1 / 2 : ℝ) * Real.sqrt (4 - ν ^ 2) := by rfl

/-- Strict positivity `0 < dampedOscFreq ν` in the underdamped regime `|ν| < 2`. -/
theorem dampedOscFreq_pos {ν : ℝ} (hν : |ν| < 2) : 0 < dampedOscFreq ν := by
  rw [dampedOscFreq_def]
  have h1 := abs_lt.mp hν
  have hpos : 0 < Real.sqrt (4 - ν ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  positivity

/-- Pythagorean identity `(dampedOscFreq ν)² + (ν / 2)² = 1` for `|ν| ≤ 2`. -/
theorem dampedOscFreq_sq_add {ν : ℝ} (hν : |ν| ≤ 2) :
    (dampedOscFreq ν) ^ 2 + (ν / 2) ^ 2 = 1 := by
  have h1 := abs_le.mp hν
  rw [dampedOscFreq_def, mul_pow, Real.sq_sqrt (by nlinarith)]
  ring

/-- Smoothness of `dampedOscHam` of arbitrary order. -/
theorem contDiff_dampedOscHam {s : ℕ∞ω} : ContDiff ℝ s dampedOscHam :=
  (contDiff_const.mul ((contDiff_coord0.comp (contDiff_snd.comp contDiff_fst)).pow 2)).add
    (contDiff_const.mul ((contDiff_coord0.comp (contDiff_fst.comp contDiff_fst)).pow 2))

/-- Smoothness of `dampedOscForce ν` of arbitrary order. -/
theorem contDiff_dampedOscForce (ν : ℝ) {s : ℕ∞ω} : ContDiff ℝ s (dampedOscForce ν) :=
  contDiff_scalarToConfig1.comp
    (contDiff_const.mul (contDiff_coord0.comp (contDiff_snd.comp contDiff_fst)))

/-- The fiber derivative of `dampedOscHam` is the identity on `PhaseSpace 1`. -/
theorem fiberDeriv_dampedOscHam (t : ℝ) (z : PhaseSpace 1) :
    fiberDeriv dampedOscHam t z = z := by
  refine Prod.ext rfl ?_
  simp only [fiberDeriv_snd, dampedOscHam_apply]
  rw [gradVec_add (diffAt_half_coord0_sq z.2) (differentiableAt_const _),
    gradVec_half_coord0_sq, gradVec_const, add_zero]

/-- Explicit coordinate formula `(p, -q - ν p)` for the forced Hamiltonian vector field of
`(dampedOscHam, dampedOscForce ν)`. -/
theorem vecField_dampedOsc_eq (ν : ℝ) (z : PhaseSpace 1) (t : ℝ) :
    forcedHamiltonianVecField dampedOscHam (dampedOscForce ν) z t =
      (scalarToConfig1 (z.2 0), scalarToConfig1 (-z.1 0 - ν * z.2 0)) := by
  refine Prod.ext ?_ ?_
  · simp only [forcedHamiltonianVecField_fst, dampedOscHam_apply]
    rw [gradVec_add (diffAt_half_coord0_sq z.2) (differentiableAt_const _),
      gradVec_half_coord0_sq, gradVec_const, add_zero, scalarToConfig1_coord]
  · simp only [forcedHamiltonianVecField_snd, dampedOscHam_apply, dampedOscForce_apply]
    rw [gradVec_add (differentiableAt_const _) (diffAt_half_coord0_sq z.1),
      gradVec_const, gradVec_half_coord0_sq, zero_add]
    exact config1_ext (by simp; ring)

/-- Exact closed-form underdamped trajectory `(q̄(t), p̄(t))` of the linearly damped harmonic
oscillator starting from `z₀` at `t = 0`. -/
def dampedOscExactSol (ν : ℝ) (z₀ : PhaseSpace 1) (t : ℝ) : PhaseSpace 1 :=
  let q₀ := z₀.1 0
  let p₀ := z₀.2 0
  let ω₀ := dampedOscFreq ν
  let e := Real.exp (-(ν / 2) * t)
  (scalarToConfig1 (q₀ * e * Real.cos (ω₀ * t) +
      (1 / ω₀) * (p₀ + (ν / 2) * q₀) * e * Real.sin (ω₀ * t)),
   scalarToConfig1 (p₀ * e * Real.cos (ω₀ * t) -
      (1 / ω₀) * (q₀ + (ν / 2) * p₀) * e * Real.sin (ω₀ * t)))

theorem dampedOscExactSol_def (ν : ℝ) (z₀ : PhaseSpace 1) (t : ℝ) :
    dampedOscExactSol ν z₀ t =
      let q₀ := z₀.1 0
      let p₀ := z₀.2 0
      let ω₀ := dampedOscFreq ν
      let e := Real.exp (-(ν / 2) * t)
      (scalarToConfig1 (q₀ * e * Real.cos (ω₀ * t) +
          (1 / ω₀) * (p₀ + (ν / 2) * q₀) * e * Real.sin (ω₀ * t)),
       scalarToConfig1 (p₀ * e * Real.cos (ω₀ * t) -
          (1 / ω₀) * (q₀ + (ν / 2) * p₀) * e * Real.sin (ω₀ * t))) := by rfl

@[simp] theorem dampedOscExactSol_zero (ν : ℝ) (z₀ : PhaseSpace 1) :
    dampedOscExactSol ν z₀ 0 = z₀ :=
  phase1_ext (by simp [dampedOscExactSol_def]) (by simp [dampedOscExactSol_def])

private lemma hasDerivAt_exp_cos_sin (a ω₀ t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (a * τ) * Real.cos (ω₀ * τ))
      (Real.exp (a * t) * (a * Real.cos (ω₀ * t) - ω₀ * Real.sin (ω₀ * t))) t ∧
    HasDerivAt (fun τ ↦ Real.exp (a * τ) * Real.sin (ω₀ * τ))
      (Real.exp (a * t) * (a * Real.sin (ω₀ * t) + ω₀ * Real.cos (ω₀ * t))) t := by
  have ha : HasDerivAt (fun τ ↦ a * τ) a t := by simpa using (hasDerivAt_id t).const_mul a
  have hω : HasDerivAt (fun τ ↦ ω₀ * τ) ω₀ t := by simpa using (hasDerivAt_id t).const_mul ω₀
  refine ⟨(ha.exp.mul hω.cos).congr_deriv (by ring), (ha.exp.mul hω.sin).congr_deriv (by ring)⟩

/-- In the underdamped regime `0 ≤ ν < 2`, `dampedOscExactSol ν z₀` satisfies the forced
Hamiltonian ODE of `(dampedOscHam, dampedOscForce ν)` at every time `t ∈ ℝ`. -/
theorem hasDerivAt_dampedOscExactSol {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2)
    (z₀ : PhaseSpace 1) (t : ℝ) :
    HasDerivAt (dampedOscExactSol ν z₀)
      (forcedHamiltonianVecField dampedOscHam (dampedOscForce ν)
        (dampedOscExactSol ν z₀ t) t) t := by
  have habs : |ν| < 2 := abs_lt.mpr ⟨by linarith, hν₂⟩
  have hω_ne : dampedOscFreq ν ≠ 0 := (dampedOscFreq_pos habs).ne'
  have hω2 : (dampedOscFreq ν) ^ 2 = 1 - (ν / 2) ^ 2 := by
    linear_combination dampedOscFreq_sq_add habs.le
  obtain ⟨hd_ec, hd_es⟩ := hasDerivAt_exp_cos_sin (-(ν / 2)) (dampedOscFreq ν) t
  rw [vecField_dampedOsc_eq]
  have hq : HasDerivAt (fun τ ↦ (z₀.1 0) *
        (Real.exp (-(ν / 2) * τ) * Real.cos (dampedOscFreq ν * τ)) +
      (1 / dampedOscFreq ν) * (z₀.2 0 + (ν / 2) * z₀.1 0) *
        (Real.exp (-(ν / 2) * τ) * Real.sin (dampedOscFreq ν * τ)))
      ((dampedOscExactSol ν z₀ t).2 0) t := by
    refine ((hd_ec.const_mul (z₀.1 0)).add
      (hd_es.const_mul ((1 / dampedOscFreq ν) * (z₀.2 0 + (ν / 2) * z₀.1 0)))).congr_deriv ?_
    rw [dampedOscExactSol_def]; dsimp only
    rw [scalarToConfig1_apply_zero]
    field_simp [hω_ne]; ring_nf; rw [hω2]; ring
  have hp : HasDerivAt (fun τ ↦ (z₀.2 0) *
        (Real.exp (-(ν / 2) * τ) * Real.cos (dampedOscFreq ν * τ)) -
      (1 / dampedOscFreq ν) * (z₀.1 0 + (ν / 2) * z₀.2 0) *
        (Real.exp (-(ν / 2) * τ) * Real.sin (dampedOscFreq ν * τ)))
      (-(dampedOscExactSol ν z₀ t).1 0 - ν * (dampedOscExactSol ν z₀ t).2 0) t := by
    refine ((hd_ec.const_mul (z₀.2 0)).sub
      (hd_es.const_mul ((1 / dampedOscFreq ν) * (z₀.1 0 + (ν / 2) * z₀.2 0)))).congr_deriv ?_
    rw [dampedOscExactSol_def]; dsimp only
    rw [scalarToConfig1_apply_zero, scalarToConfig1_apply_zero]
    field_simp [hω_ne]; ring_nf; rw [hω2]; ring
  have h1 : HasDerivAt (fun τ ↦ (dampedOscExactSol ν z₀ τ).1)
      (scalarToConfig1 ((dampedOscExactSol ν z₀ t).2 0)) t :=
    (hasDerivAt_scalarToConfig1 hq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ config1_ext (by
        dsimp only; rw [dampedOscExactSol_def]; dsimp only
        rw [scalarToConfig1_apply_zero, scalarToConfig1_apply_zero]; ring))
  have h2 : HasDerivAt (fun τ ↦ (dampedOscExactSol ν z₀ τ).2)
      (scalarToConfig1 (-(dampedOscExactSol ν z₀ t).1 0 - ν * (dampedOscExactSol ν z₀ t).2 0)) t :=
    (hasDerivAt_scalarToConfig1 hp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ config1_ext (by
        dsimp only; rw [dampedOscExactSol_def]; dsimp only
        rw [scalarToConfig1_apply_zero, scalarToConfig1_apply_zero]; ring))
  exact (h1.prodMk h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- For `0 ≤ ν < 2` and `0 < T`, `(dampedOscHam, dampedOscForce ν)` satisfies
`IsRegularForcedHamiltonianSystem r T` for every smoothness order `r`. -/
theorem isRegularForcedHamiltonianSystem_dampedOsc (r : ℕ) {ν T : ℝ}
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hT : 0 < T) :
    IsRegularForcedHamiltonianSystem r T dampedOscHam (dampedOscForce ν) := by
  refine ⟨hT, contDiff_dampedOscHam.contDiffOn, (contDiff_dampedOscForce ν).contDiffOn,
    fun t _ ↦ by
      rw [show fiberDeriv dampedOscHam t = id from funext (fiberDeriv_dampedOscHam t)]
      exact IsCrDiffeomorph.id (r + 1),
    fun z₀ t₀ _ ↦ ?_⟩
  let γ : ℝ → PhaseSpace 1 := fun t ↦ dampedOscExactSol ν z₀ (t - t₀)
  have hd : ∀ t : ℝ, HasDerivAt γ
      (forcedHamiltonianVecField dampedOscHam (dampedOscForce ν) (γ t) t) t := fun t ↦ by
    have hc := (hasDerivAt_dampedOscExactSol hν₀ hν₂ z₀ (t - t₀)).scomp t
      (hasDerivAt_sub_const_real t t₀)
    rw [one_smul] at hc
    exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [vecField_dampedOsc_eq, vecField_dampedOsc_eq])
  exact ⟨γ, (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn,
    by simp [γ], fun t _ ↦ (hd t).hasDerivWithinAt⟩

/-- The Lagrange-d'Alembert flow of `(dampedOscHam, dampedOscForce ν)` from `t₀ = 0` coincides
with `dampedOscExactSol ν` across `[0, T]`. -/
theorem lagrangeDAlembertFlow_dampedOsc_eq {ν T : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hT : 0 < T)
    (z₀ : PhaseSpace 1) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    lagrangeDAlembertFlow T dampedOscHam (dampedOscForce ν) t 0 z₀ =
      dampedOscExactSol ν z₀ t := by
  have hsys := isRegularForcedHamiltonianSystem_dampedOsc 0 hν₀ hν₂ hT
  have hcont : Continuous (dampedOscExactSol ν z₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_dampedOscExactSol hν₀ hν₂ z₀ s).continuousAt
  exact lagrangeDAlembertFlow_eq_of_traj hsys (Set.left_mem_Icc.mpr hT.le)
    hcont.continuousOn (dampedOscExactSol_zero ν z₀)
    (fun s _ ↦ (hasDerivAt_dampedOscExactSol hν₀ hν₂ z₀ s).hasDerivWithinAt) t ht

/-- Autonomous group property of `dampedOscExactSol ν`: evolving by `s₁ + s₂` equals evolving
by `s₁` followed by `s₂` for all `s₁, s₂ ∈ ℝ`. -/
theorem dampedOscExactSol_add {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2)
    (z₀ : PhaseSpace 1) (s₁ s₂ : ℝ) :
    dampedOscExactSol ν z₀ (s₁ + s₂) = dampedOscExactSol ν (dampedOscExactSol ν z₀ s₁) s₂ := by
  have habs : |ν| < 2 := abs_lt.mpr ⟨by linarith, hν₂⟩
  have hω_ne : dampedOscFreq ν ≠ 0 := (dampedOscFreq_pos habs).ne'
  have hω2 : (dampedOscFreq ν) ^ 2 = 1 - (ν / 2) ^ 2 := by
    linear_combination dampedOscFreq_sq_add habs.le
  have hexp : Real.exp (-(ν / 2) * (s₁ + s₂)) =
      Real.exp (-(ν / 2) * s₁) * Real.exp (-(ν / 2) * s₂) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcos : Real.cos (dampedOscFreq ν * (s₁ + s₂)) =
      Real.cos (dampedOscFreq ν * s₁) * Real.cos (dampedOscFreq ν * s₂) -
        Real.sin (dampedOscFreq ν * s₁) * Real.sin (dampedOscFreq ν * s₂) := by
    rw [mul_add, Real.cos_add]
  have hsin : Real.sin (dampedOscFreq ν * (s₁ + s₂)) =
      Real.sin (dampedOscFreq ν * s₁) * Real.cos (dampedOscFreq ν * s₂) +
        Real.cos (dampedOscFreq ν * s₁) * Real.sin (dampedOscFreq ν * s₂) := by
    rw [mul_add, Real.sin_add]
  refine phase1_ext ?_ ?_ <;>
    { rw [dampedOscExactSol_def, dampedOscExactSol_def, dampedOscExactSol_def]; dsimp only
      simp only [scalarToConfig1_apply_zero, hexp, hcos, hsin]
      field_simp [hω_ne]; ring_nf; rw [hω2]; ring }

/-- For `0 ≤ ν < 2` and `0 < Δt`, the time-`Δt` damped harmonic oscillator map belongs to
`LagrangeDAlembertMapSet 1 r` for every `r : ℕ`. -/
theorem dampedOscFlow_mem_lagrangeDAlembertMapSet (r : ℕ) {ν Δt : ℝ}
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hΔt : 0 < Δt) :
    (fun z₀ ↦ dampedOscExactSol ν z₀ Δt) ∈ LagrangeDAlembertMapSet 1 r := by
  have hsys := isRegularForcedHamiltonianSystem_dampedOsc r hν₀ hν₂ hΔt
  have heq : (fun z₀ ↦ dampedOscExactSol ν z₀ Δt) =
      lagrangeDAlembertFlow Δt dampedOscHam (dampedOscForce ν) Δt 0 :=
    funext fun z₀ ↦ (lagrangeDAlembertFlow_dampedOsc_eq hν₀ hν₂ hΔt z₀
      (Set.right_mem_Icc.mpr hΔt.le)).symm
  rw [heq]; exact lagrangeDAlembertFlow_mem_mapSet hsys

private def dampedOscStepCLM (ν Δt : ℝ) : PhaseSpace 1 →L[ℝ] PhaseSpace 1 :=
  let ω₀ := dampedOscFreq ν
  let e := Real.exp (-(ν / 2) * Δt)
  let c := Real.cos (ω₀ * Δt)
  let s := Real.sin (ω₀ * Δt)
  let qProj : PhaseSpace 1 →L[ℝ] ℝ := coord0CLM.comp (ContinuousLinearMap.fst ℝ _ _)
  let pProj : PhaseSpace 1 →L[ℝ] ℝ := coord0CLM.comp (ContinuousLinearMap.snd ℝ _ _)
  (scalarToConfig1CLM.comp ((e * (c + (ν / 2) * (1 / ω₀) * s)) • qProj +
      (e * ((1 / ω₀) * s)) • pProj)).prod
    (scalarToConfig1CLM.comp ((-e * ((1 / ω₀) * s)) • qProj +
      (e * (c - (ν / 2) * (1 / ω₀) * s)) • pProj))

private lemma dampedOscStepCLM_apply (ν Δt : ℝ) (z : PhaseSpace 1) :
    dampedOscStepCLM ν Δt z = dampedOscExactSol ν z Δt := by
  refine phase1_ext ?_ ?_ <;>
    { simp only [dampedOscStepCLM, dampedOscExactSol_def, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', coord0CLM_apply, scalarToConfig1CLM_apply,
        scalarToConfig1_apply_zero, smul_eq_mul]
      ring }

/-- Exact symplectic contraction law `ω(DF_{Δt}(z) u, DF_{Δt}(z) w) = exp(-ν Δt) * ω(u, w)` for
the linearly damped harmonic oscillator flow in the underdamped regime `0 ≤ ν < 2`. -/
theorem stdSymplecticForm_fderiv_dampedOscExactSol {ν Δt : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2)
    (z u w : PhaseSpace 1) :
    TauCeti.stdSymplecticForm (fderiv ℝ (fun z₀ ↦ dampedOscExactSol ν z₀ Δt) z u)
      (fderiv ℝ (fun z₀ ↦ dampedOscExactSol ν z₀ Δt) z w) =
      Real.exp (-ν * Δt) * TauCeti.stdSymplecticForm u w := by
  have habs : |ν| < 2 := abs_lt.mpr ⟨by linarith, hν₂⟩
  have hω_ne : dampedOscFreq ν ≠ 0 := (dampedOscFreq_pos habs).ne'
  have hω_inv2 : (dampedOscFreq ν) ^ 2 * (1 / dampedOscFreq ν) ^ 2 = 1 := by field_simp [hω_ne]
  have hω_sq := dampedOscFreq_sq_add habs.le
  have hlin : (fun z₀ ↦ dampedOscExactSol ν z₀ Δt) = ⇑(dampedOscStepCLM ν Δt) :=
    funext fun z₀ ↦ (dampedOscStepCLM_apply ν Δt z₀).symm
  rw [hlin, (dampedOscStepCLM ν Δt).fderiv, dampedOscStepCLM_apply, dampedOscStepCLM_apply]
  have hexp_sq : Real.exp (-(ν / 2) * Δt) * Real.exp (-(ν / 2) * Δt) = Real.exp (-ν * Δt) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcs := Real.cos_sq_add_sin_sq (dampedOscFreq ν * Δt)
  simp only [TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, Fin.sum_univ_one,
    RCLike.inner_apply, conj_trivial, dampedOscExactSol_def, scalarToConfig1_apply_zero]
  set ω₀ := dampedOscFreq ν
  set e := Real.exp (-(ν / 2) * Δt)
  set c := Real.cos (ω₀ * Δt)
  set s := Real.sin (ω₀ * Δt)
  have hdet : e * e * (c ^ 2 + (1 / ω₀) ^ 2 * (1 - (ν / 2) ^ 2) * s ^ 2) =
      Real.exp (-ν * Δt) := by
    have h1 : (1 / ω₀) ^ 2 * (1 - (ν / 2) ^ 2) = 1 := by
      linear_combination -(1 / ω₀) ^ 2 * hω_sq + hω_inv2
    rw [h1, one_mul, hcs, mul_one, hexp_sq]
  linear_combination (w.2 0 * u.1 0 - u.2 0 * w.1 0) * hdet

/-- Strict non-symplecticity of the damped harmonic oscillator flow when `0 < ν < 2` and `0 < Δt`:
the canonical basis pair `(e₀, 0), (0, e₀)` violates symplectic invariance. -/
theorem not_symplectic_dampedOscExactSol {ν Δt : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2) (hΔt : 0 < Δt)
    (z : PhaseSpace 1) :
    let u : PhaseSpace 1 := (scalarToConfig1 1, 0)
    let w : PhaseSpace 1 := (0, scalarToConfig1 1)
    TauCeti.stdSymplecticForm (fderiv ℝ (fun z₀ ↦ dampedOscExactSol ν z₀ Δt) z u)
      (fderiv ℝ (fun z₀ ↦ dampedOscExactSol ν z₀ Δt) z w) ≠
      TauCeti.stdSymplecticForm u w := by
  intro u w h
  rw [stdSymplecticForm_fderiv_dampedOscExactSol hν₀.le hν₂ z u w] at h
  have hω1 : TauCeti.stdSymplecticForm u w = 1 := by
    rw [TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply]; simp [u, w]
  rw [hω1, mul_one] at h
  linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -ν * Δt < 0)]

/-- Parametric membership of `(z₀, ν) ↦ dampedOscExactSol ν z₀ Δt` in
`ParamLagrangeDAlembertMapSet 1 1 r { μ | 0 < μ 0 ∧ μ 0 < 2 }` for `0 < Δt`. -/
theorem dampedOscParamFlow_mem_paramLagrangeDAlembertMapSet (r : ℕ) {Δt : ℝ} (hΔt : 0 < Δt) :
    (fun x : PhaseSpace 1 × ConfigSpace 1 ↦ dampedOscExactSol (x.2 0) x.1 Δt) ∈
      ParamLagrangeDAlembertMapSet 1 1 r { μ : ConfigSpace 1 | 0 < μ 0 ∧ μ 0 < 2 } := by
  let I : Set (ConfigSpace 1) := { μ : ConfigSpace 1 | 0 < μ 0 ∧ μ 0 < 2 }
  have hI : IsOpen I := (isOpen_lt continuous_const continuous_coord0).inter
    (isOpen_lt continuous_coord0 continuous_const)
  let H_p : PhaseSpace 1 × ℝ × ConfigSpace 1 → ℝ := fun x ↦ dampedOscHam (x.1, x.2.1)
  let f_p : PhaseSpace 1 × ℝ × ConfigSpace 1 → ConfigSpace 1 :=
    fun x ↦ dampedOscForce (x.2.2 0) (x.1, x.2.1)
  have hHp : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H_p :=
    contDiff_dampedOscHam.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hfp : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f_p := contDiff_scalarToConfig1.comp
    ((contDiff_coord0.comp (contDiff_snd.comp contDiff_snd)).neg.mul
      (contDiff_coord0.comp (contDiff_snd.comp contDiff_fst)))
  have hsys : IsRegularParamForcedHamiltonianSystem r Δt I H_p f_p := by
    refine ⟨hΔt, hI, hHp.contDiffOn, hfp.contDiffOn,
      fun t _ μ _ ↦ ?_, fun z₀ μ hμ t₀ _ ↦ ?_⟩
    · rw [show paramFiberDeriv H_p t μ = id from funext (fiberDeriv_dampedOscHam t)]
      exact IsCrDiffeomorph.id (r + 1)
    · let γ : ℝ → PhaseSpace 1 := fun t ↦ dampedOscExactSol (μ 0) z₀ (t - t₀)
      have hd : ∀ t : ℝ, HasDerivAt γ (paramForcedHamiltonianVecField H_p f_p (γ t) t μ) t :=
        fun t ↦ by
          have hc := (hasDerivAt_dampedOscExactSol hμ.1.le hμ.2 z₀ (t - t₀)).scomp t
            (hasDerivAt_sub_const_real t t₀)
          rw [one_smul] at hc
          exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
            change forcedHamiltonianVecField dampedOscHam (dampedOscForce (μ 0)) (γ t) (t - t₀) =
              forcedHamiltonianVecField dampedOscHam (dampedOscForce (μ 0)) (γ t) t
            rw [vecField_dampedOsc_eq, vecField_dampedOsc_eq])
      exact ⟨γ, (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn,
        by simp [γ], fun t _ ↦ (hd t).hasDerivWithinAt⟩
  have heq : Set.EqOn (fun x : PhaseSpace 1 × ConfigSpace 1 ↦ dampedOscExactSol (x.2 0) x.1 Δt)
      (paramLagrangeDAlembertFlow Δt H_p f_p Δt 0) (Set.univ ×ˢ I) := by
    rintro ⟨z₀, μ⟩ ⟨_, hμ⟩
    have hd : ∀ t : ℝ, HasDerivAt (dampedOscExactSol (μ 0) z₀)
        (paramForcedHamiltonianVecField H_p f_p (dampedOscExactSol (μ 0) z₀ t) t μ) t :=
      fun t ↦ hasDerivAt_dampedOscExactSol hμ.1.le hμ.2 z₀ t
    exact (paramLagrangeDAlembertFlow_eq_of_traj hsys (Set.left_mem_Icc.mpr hΔt.le)
      (x := (z₀, μ)) hμ (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
      (dampedOscExactSol_zero (μ 0) z₀) (fun t _ ↦ (hd t).hasDerivWithinAt)
      Δt (Set.right_mem_Icc.mpr hΔt.le)).symm
  rw [mem_paramLagrangeDAlembertMapSet]
  exact ⟨(contDiffOn_paramLagrangeDAlembertFlow hsys (Set.left_mem_Icc.mpr hΔt.le)
    (Set.right_mem_Icc.mpr hΔt.le)).congr heq, Δt, H_p, f_p, hsys, heq⟩

/-- Uniform `N_side × N_side` training grid point on `[-1, 1] × [-1, 1]` with coordinates
`-1 + 2 * i / (N_side - 1)`. -/
def trainGridPoint (N_side : ℕ) (i j : Fin N_side) : PhaseSpace 1 :=
  (scalarToConfig1 (-1 + 2 * (i : ℝ) / ((N_side : ℝ) - 1)),
   scalarToConfig1 (-1 + 2 * (j : ℝ) / ((N_side : ℝ) - 1)))

theorem trainGridPoint_def (N_side : ℕ) (i j : Fin N_side) :
    trainGridPoint N_side i j =
      (scalarToConfig1 (-1 + 2 * (i : ℝ) / ((N_side : ℝ) - 1)),
       scalarToConfig1 (-1 + 2 * (j : ℝ) / ((N_side : ℝ) - 1))) := by rfl

/-- Every training grid point for `2 ≤ N_side` lies in `[-1, 1] × [-1, 1]`. -/
theorem trainGridPoint_mem_unitSquare {N_side : ℕ} (hN : 2 ≤ N_side) (i j : Fin N_side) :
    (trainGridPoint N_side i j).1 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      (trainGridPoint N_side i j).2 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hden : (0 : ℝ) < (N_side : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N_side : ℝ) := by exact_mod_cast hN
    linarith
  have hcoord : ∀ k : Fin N_side, -1 ≤ -1 + 2 * (k : ℝ) / ((N_side : ℝ) - 1) ∧
      -1 + 2 * (k : ℝ) / ((N_side : ℝ) - 1) ≤ 1 := fun k ↦ by
    have hk : (k : ℝ) + 1 ≤ (N_side : ℝ) := by exact_mod_cast k.isLt
    refine ⟨by linarith [div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k.val)) hden.le], ?_⟩
    rw [← le_sub_iff_add_le', div_le_iff₀ hden]; linarith
  exact ⟨hcoord i, hcoord j⟩

/-- Uniform `7 × 7` evaluation test grid point on `[-3/4, 3/4] × [-3/4, 3/4]` with coordinates
`-3/4 + (1/4) * i`. -/
def testGridPoint (i j : Fin 7) : PhaseSpace 1 :=
  (scalarToConfig1 (-(3 / 4 : ℝ) + (1 / 4 : ℝ) * (i : ℝ)),
   scalarToConfig1 (-(3 / 4 : ℝ) + (1 / 4 : ℝ) * (j : ℝ)))

theorem testGridPoint_def (i j : Fin 7) :
    testGridPoint i j =
      (scalarToConfig1 (-(3 / 4 : ℝ) + (1 / 4 : ℝ) * (i : ℝ)),
       scalarToConfig1 (-(3 / 4 : ℝ) + (1 / 4 : ℝ) * (j : ℝ))) := by rfl

/-- Disjointness of the `20 × 20` training grid and the `7 × 7` test grid in `PhaseSpace 1`. -/
theorem trainGridPoint_ne_testGridPoint (i j : Fin 20) (i' j' : Fin 7) :
    trainGridPoint 20 i j ≠ testGridPoint i' j' := by
  intro h
  have h1 : -1 + 2 * (i : ℝ) / ((20 : ℝ) - 1) = -(3 / 4 : ℝ) + (1 / 4 : ℝ) * (i' : ℝ) := by
    simpa [trainGridPoint, testGridPoint] using congrArg (fun z : PhaseSpace 1 ↦ z.1 0) h
  have hlin : (8 : ℝ) * (i : ℝ) = (19 : ℝ) * ((i' : ℝ) + 1) := by linarith
  have hnat : 8 * i.val = 19 * (i'.val + 1) := by exact_mod_cast hlin
  omega

/-- Averaged Euclidean phase-space trajectory error over the `7 × 7 = 49` test trajectories. -/
def avgTrajError {n : ℕ} (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n) (t : ℝ) : ℝ :=
  (1 / 49 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7,
    ‖phaseToConfigEquiv n (traj i j t - refTraj i j t)‖

theorem avgTrajError_def {n : ℕ} (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n) (t : ℝ) :
    avgTrajError traj refTraj t =
      (1 / 49 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7,
        ‖phaseToConfigEquiv n (traj i j t - refTraj i j t)‖ := by rfl

@[simp, grind =] theorem avgTrajError_apply {n : ℕ}
    (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n) (t : ℝ) :
    avgTrajError traj refTraj t =
      (1 / 49 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7,
        ‖phaseToConfigEquiv n (traj i j t - refTraj i j t)‖ := by rfl

/-- Nonnegativity of the averaged trajectory error functional `avgTrajError`. -/
theorem avgTrajError_nonneg {n : ℕ} (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n) (t : ℝ) :
    0 ≤ avgTrajError traj refTraj t :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- The averaged trajectory error `avgTrajError` vanishes at time `t` if and only if all `49`
trajectories match the reference trajectories at `t`. -/
theorem avgTrajError_eq_zero_iff {n : ℕ} (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n)
    (t : ℝ) :
    avgTrajError traj refTraj t = 0 ↔ ∀ i j : Fin 7, traj i j t = refTraj i j t := by
  rw [avgTrajError_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 49 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [h i j]⟩
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp
    (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact sub_eq_zero.mp ((phaseToConfigEquiv n).map_eq_zero_iff.mp (norm_eq_zero.mp hij))

/-- Averaged absolute Hamiltonian error over the `7 × 7 = 49` test trajectories. -/
def avgHamError {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n) (t : ℝ) : ℝ :=
  (1 / 49 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7,
    |H (traj i j t, t) - H (refTraj i j t, t)|

theorem avgHamError_def {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n) (t : ℝ) :
    avgHamError H traj refTraj t =
      (1 / 49 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7,
        |H (traj i j t, t) - H (refTraj i j t, t)| := by rfl

@[simp, grind =] theorem avgHamError_apply {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n) (t : ℝ) :
    avgHamError H traj refTraj t =
      (1 / 49 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7,
        |H (traj i j t, t) - H (refTraj i j t, t)| := by rfl

/-- Nonnegativity of the averaged Hamiltonian error functional `avgHamError`. -/
theorem avgHamError_nonneg {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n) (t : ℝ) :
    0 ≤ avgHamError H traj refTraj t :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- The averaged Hamiltonian error `avgHamError` vanishes at time `t` if and only if the
Hamiltonian values match along all `49` test trajectories at `t`. -/
theorem avgHamError_eq_zero_iff {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (traj refTraj : Fin 7 → Fin 7 → ℝ → PhaseSpace n) (t : ℝ) :
    avgHamError H traj refTraj t = 0 ↔
      ∀ i j : Fin 7, H (traj i j t, t) = H (refTraj i j t, t) := by
  rw [avgHamError_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 49 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [h i j]⟩
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
    (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact sub_eq_zero.mp (abs_eq_zero.mp hij)

end DampedHarmonicOscillator

end Papers.arxiv_2608_19688
end
end
