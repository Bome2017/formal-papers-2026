module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanta Ban, Seddik M. Djouadi, Kevin
   Tomsovic, "Distributed Attraction-Repulsion Potential for Multi-Agent Formation Control",
   arXiv:2605.01161 (v1), https://arxiv.org/abs/2605.01161v1, DOI:
   https://doi.org/10.1109/ACC62118.2026.11615769. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.DissipativeGradientDecay
public import Papers.arxiv_2605_01161.Potential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Trajectories, Energy Dissipation, and Asymptotic Velocity Decay

Formalizes phase-space regularity, trajectory uniqueness, energy dissipation, velocity bounds,
momentum laws, and asymptotic velocity decay for the damped multi-agent Lennard-Jones system
(`arXiv:2605.01161v1`, Ban–Djouadi–Tomsovic), under standard Lean axioms.

## Main declarations

- `collisionFreePhaseSet`, `analyticOnNhd_ljStateVectorField`, `contDiffOn_ljStateVectorField`,
  `IsLJGlobalTrajectory`, `IsLJGlobalTrajectory.hasDerivAt_snd_netForce`,
  `IsLJGlobalTrajectory.eqOn_Ici_of_eq_zero`: phase-space regularity and global trajectories.
- `IsLJGlobalTrajectory.hasDerivAt_totalEnergy`,
  `IsLJGlobalTrajectory.hasDerivAt_totalEnergy_uniform`,
  `IsLJGlobalTrajectory.antitoneOn_totalEnergy`, `IsLJGlobalTrajectory.exists_tendsto_totalEnergy`,
  `IsLJGlobalTrajectory.integral_Ioi_sum_norm_vel_sq_eq`,
  `IsLJGlobalTrajectory.sum_vel_eq_exp_smul_of_uniform`,
  `IsLJGlobalTrajectory.sum_pos_eq_of_sum_vel_zero`: energy dissipation and momentum laws.
- `neg_mul_choose_le_sInf_range_totalPotential`, `sInf_range_totalPotential_two`,
  `kineticEnergy_le_of_totalEnergy_le`, `norm_velocity_sq_le_of_totalEnergy_le`,
  `norm_vel_le_of_totalEnergy_le`, `errata_eq27_eq28_unedited_sign_counterexample`,
  `IsLJGlobalTrajectory.collisionLowerBound_le_pairDist`,
  `IsLJGlobalTrajectory.tendsto_velocity_zero`: sublevel velocity bounds and velocity decay.

## Source correspondence & Formalization notes

From `ACC2026_arxiv2.tex`: `\label{eq1}` (164–168), `\label{eq20}`
(392–398), and `\label{eq27}`, `\label{eq28}` (483–501). Equations (27)–(28) carry a sign
correction ($E_0 + a\binom{N}{2}$ rather than $E_0 - a\binom{N}{2}$), certified by
`errata_eq27_eq28_unedited_sign_counterexample` and repaired in
`kineticEnergy_le_of_totalEnergy_le` and `norm_velocity_sq_le_of_totalEnergy_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_01161

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Topology

private lemma continuousAt_sum {α X : Type*} [TopologicalSpace X] {s : Finset α}
    {f : α → X → ℝ} {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (.of_forall fun y ↦ Pi.add_apply _ _ y)

private lemma continuous_sum_univ {ι E : Type*} [Fintype ι] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] :
    Continuous (fun x : ι → E ↦ ∑ i : ι, x i) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x : ι → E ↦ ∑ i ∈ s, x i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      convert (continuous_apply a).add ih using 1
  exact h Finset.univ

/-! ### 1. Global Trajectories, Energy Dissipation, and Momentum Laws -/

section GlobalWellPosedness

variable {N d : ℕ}

/-- Open collision-free phase domain
$\Omega_{\mathrm{cf}} = ((\mathbb{R}^d)^N \setminus \mathcal{C}) \times (\mathbb{R}^d)^N$. -/
def collisionFreePhaseSet (N d : ℕ) : Set (PhaseState N d) :=
  {z | IsCollisionFreeConfig z.1}

/-- Definitional equality for `collisionFreePhaseSet`. -/
lemma collisionFreePhaseSet_def (N d : ℕ) :
    collisionFreePhaseSet N d = {z : PhaseState N d | IsCollisionFreeConfig z.1} := rfl

/-- Membership characterization for `collisionFreePhaseSet`. -/
@[simp, grind =]
lemma mem_collisionFreePhaseSet_iff {z : PhaseState N d} :
    z ∈ collisionFreePhaseSet N d ↔ IsCollisionFreeConfig z.1 := Iff.rfl

/-- Product decomposition `collisionFreePhaseSet N d = collisionFreeSet N d ×ˢ Set.univ`. -/
lemma collisionFreePhaseSet_eq_prod (N d : ℕ) :
    collisionFreePhaseSet N d = (collisionFreeSet N d) ×ˢ (Set.univ : Set (Config N d)) := by
  ext z; simp [collisionFreePhaseSet]

/-- The collision-free phase domain `collisionFreePhaseSet N d` is open in `PhaseState N d`. -/
theorem isOpen_collisionFreePhaseSet (N d : ℕ) : IsOpen (collisionFreePhaseSet N d) := by
  rw [collisionFreePhaseSet_eq_prod]
  exact (isOpen_collisionFreeSet N d).prod isOpen_univ

/-- The state-space vector field `ljStateVectorField m c a σ` is real-analytic at every
collision-free phase state `z`. -/
theorem analyticAt_ljStateVectorField (m c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ)
    {z : PhaseState N d} (hz : IsCollisionFreeConfig z.1) :
    AnalyticAt ℝ (ljStateVectorField m c a σ) z := by
  refine (ContinuousLinearMap.snd ℝ (Config N d) (Config N d)).analyticAt z |>.prod
    (AnalyticAt.pi fun i ↦ ?_)
  have hsnd_i : AnalyticAt ℝ (fun w : PhaseState N d ↦ w.2 i) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i).comp
      (ContinuousLinearMap.snd ℝ (Config N d) (Config N d))).analyticAt z
  have hgrad_i : AnalyticAt ℝ (fun w : PhaseState N d ↦ potentialGrad a σ w.1 i) z :=
    (analyticAt_potentialGrad_apply a σ hz i).comp
      ((ContinuousLinearMap.fst ℝ (Config N d) (Config N d)).analyticAt z)
  exact (analyticAt_const (v := (m i)⁻¹)).smul
    (((analyticAt_const (v := -c i)).smul hsnd_i).sub hgrad_i)

/-- The state-space vector field `ljStateVectorField m c a σ` is real-analytic on the open
collision-free phase domain `collisionFreePhaseSet N d`. -/
theorem analyticOnNhd_ljStateVectorField (m c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    AnalyticOnNhd ℝ (ljStateVectorField m c a σ) (collisionFreePhaseSet N d) :=
  fun _ hz ↦ analyticAt_ljStateVectorField m c a σ hz

/-- The state-space vector field `ljStateVectorField m c a σ` is $C^\infty$ on the open
collision-free phase domain `collisionFreePhaseSet N d`. -/
theorem contDiffOn_ljStateVectorField (m c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    ContDiffOn ℝ ⊤ (ljStateVectorField m c a σ) (collisionFreePhaseSet N d) :=
  fun z hz ↦ (analyticOnNhd_ljStateVectorField m c a σ z hz).contDiffAt.contDiffWithinAt

/-- A curve $z \colon \mathbb{R} \to \mathrm{PhaseState}\, N\, d$ is a global forward trajectory of
the damped multi-agent Lennard-Jones system starting at $z_0$ if $z(0) = z_0$, $z(t)$ remains
collision-free for all $t \ge 0$, and $\dot{z}(t) = \mathrm{ljStateVectorField}\, m\, c\, a\,
\sigma\, (z(t))$ for all $t \ge 0$. -/
def IsLJGlobalTrajectory (m c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (z₀ : PhaseState N d) (z : ℝ → PhaseState N d) : Prop :=
  z 0 = z₀ ∧ (∀ t ≥ 0, IsCollisionFreeConfig (z t).1) ∧
    ∀ t ≥ 0, HasDerivAt z (ljStateVectorField m c a σ (z t)) t

/-- Definitional equality for `IsLJGlobalTrajectory`. -/
lemma isLJGlobalTrajectory_def (m c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (z₀ : PhaseState N d) (z : ℝ → PhaseState N d) :
    IsLJGlobalTrajectory m c a σ z₀ z =
      (z 0 = z₀ ∧ (∀ t ≥ 0, IsCollisionFreeConfig (z t).1) ∧
        ∀ t ≥ 0, HasDerivAt z (ljStateVectorField m c a σ (z t)) t) := rfl

/-- Membership/iff characterization for `IsLJGlobalTrajectory`. -/
@[simp, grind =]
lemma isLJGlobalTrajectory_iff {m c : Fin N → ℝ} {a : ℝ} {σ : Fin N → Fin N → ℝ}
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d} :
    IsLJGlobalTrajectory m c a σ z₀ z ↔
      z 0 = z₀ ∧ (∀ t ≥ 0, IsCollisionFreeConfig (z t).1) ∧
        ∀ t ≥ 0, HasDerivAt z (ljStateVectorField m c a σ (z t)) t := Iff.rfl

namespace IsLJGlobalTrajectory

variable {m c : Fin N → ℝ} {a : ℝ} {σ : Fin N → Fin N → ℝ}
  {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}

/-- Initial condition `z 0 = z₀` of a global trajectory. -/
theorem apply_zero (hz : IsLJGlobalTrajectory m c a σ z₀ z) : z 0 = z₀ := hz.1

/-- Collision-freeness along a global trajectory for all $t \ge 0$. -/
theorem isCollisionFreeConfig (hz : IsLJGlobalTrajectory m c a σ z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    IsCollisionFreeConfig (z t).1 := hz.2.1 t ht

/-- Membership in `collisionFreePhaseSet` along a global trajectory for all $t \ge 0$. -/
theorem mem_collisionFreePhaseSet (hz : IsLJGlobalTrajectory m c a σ z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    z t ∈ collisionFreePhaseSet N d := hz.isCollisionFreeConfig ht

/-- Full derivative of a global trajectory at any $t \ge 0$. -/
theorem hasDerivAt (hz : IsLJGlobalTrajectory m c a σ z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt z (ljStateVectorField m c a σ (z t)) t := hz.2.2 t ht

/-- Forward derivative within $[0, \infty)$ of a global trajectory at any $t \ge 0$. -/
theorem hasDerivWithinAt_Ici (hz : IsLJGlobalTrajectory m c a σ z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt z (ljStateVectorField m c a σ (z t)) (Set.Ici 0) t :=
  (hz.hasDerivAt ht).hasDerivWithinAt

/-- Continuity of a global trajectory on $[0, \infty)$. -/
theorem continuousOn (hz : IsLJGlobalTrajectory m c a σ z₀ z) :
    ContinuousOn z (Set.Ici 0) :=
  fun _ ht ↦ (hz.hasDerivAt ht).continuousAt.continuousWithinAt

/-- Position derivative $\dot{\mathbf{x}}_i(t) = \mathbf{v}_i(t)$ along a global trajectory. -/
theorem hasDerivAt_fst (hz : IsLJGlobalTrajectory m c a σ z₀ z) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    HasDerivAt (fun s ↦ (z s).1 i) ((z t).2 i) t :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i).comp
    (ContinuousLinearMap.fst ℝ (Config N d) (Config N d))).hasFDerivAt.comp_hasDerivAt
    t (hz.hasDerivAt ht)

/-- Velocity derivative $\dot{\mathbf{v}}_i(t) = m_i^{-1}(-c_i \mathbf{v}_i(t) -
\nabla_{\mathbf{x}_i} U(\mathbf{x}(t)))$ along a global trajectory. -/
theorem hasDerivAt_snd (hz : IsLJGlobalTrajectory m c a σ z₀ z) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    HasDerivAt (fun s ↦ (z s).2 i)
      ((m i)⁻¹ • (-c i • (z t).2 i - potentialGrad a σ (z t).1 i)) t :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i).comp
    (ContinuousLinearMap.snd ℝ (Config N d) (Config N d))).hasFDerivAt.comp_hasDerivAt
    t (hz.hasDerivAt ht)

/-- Velocity equation of motion $\dot{\mathbf{v}}_i(t) = m_i^{-1}(-c_i \mathbf{v}_i(t) +
\mathbf{F}_i(\mathbf{x}(t)))$ along a global trajectory in net-force form. -/
theorem hasDerivAt_snd_netForce (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    HasDerivAt (fun s ↦ (z s).2 i)
      ((m i)⁻¹ • (-c i • (z t).2 i + netForce a σ (z t).1 i)) t := by
  simpa only [netForce_apply, ← sub_eq_add_neg] using hz.hasDerivAt_snd ht i

/-- Any two global forward trajectories starting from the same initial state $z_0$ agree on
$[0, \infty)$. -/
theorem eqOn_Ici_of_eq_zero {z₁ z₂ : ℝ → PhaseState N d}
    (hz₁ : IsLJGlobalTrajectory m c a σ z₀ z₁)
    (hz₂ : IsLJGlobalTrajectory m c a σ z₀ z₂) :
    Set.EqOn z₁ z₂ (Set.Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open (isOpen_collisionFreePhaseSet N d)
    ((contDiffOn_ljStateVectorField m c a σ).of_le le_top)
    (fun _ ht ↦ ⟨hz₁.mem_collisionFreePhaseSet ht, hz₁.hasDerivWithinAt_Ici ht⟩)
    (fun _ ht ↦ ⟨hz₂.mem_collisionFreePhaseSet ht, hz₂.hasDerivWithinAt_Ici ht⟩)
    (hz₁.apply_zero.trans hz₂.apply_zero.symm)

/-- Instantaneous energy dissipation law $\frac{d}{dt} E(z(t)) = -\sum_{i=1}^N c_i \|v_i(t)\|^2$
along a global trajectory. -/
theorem hasDerivAt_totalEnergy (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, m i ≠ 0) (hσ : ∀ i j, σ i j = σ j i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ totalEnergy m a σ (z s))
      (-∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2) t :=
  Papers.arxiv_2605_01161.hasDerivAt_totalEnergy hm a hσ (hz.isCollisionFreeConfig ht)
    (hz.hasDerivAt_fst ht) (hz.hasDerivAt_snd ht)

/-- Instantaneous energy dissipation law $\frac{d}{dt} E(\mathbf{z}(t)) = -\gamma \sum_{i=1}^N
\|\mathbf{v}_i(t)\|^2$ along a global trajectory with uniform damping $c_i \equiv \gamma$. -/
theorem hasDerivAt_totalEnergy_uniform {γ : ℝ}
    (hz : IsLJGlobalTrajectory m (fun _ ↦ γ) a σ z₀ z)
    (hm : ∀ i, m i ≠ 0) (hσ : ∀ i j, σ i j = σ j i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ totalEnergy m a σ (z s)) (-γ * ∑ i : Fin N, ‖(z t).2 i‖ ^ 2) t := by
  simpa only [← Finset.mul_sum, ← neg_mul] using hz.hasDerivAt_totalEnergy hm hσ ht

/-- Total mechanical energy $t \mapsto E(z(t))$ is non-increasing on $[0, \infty)$ whenever
$m_i \ne 0$, $c_i \ge 0$, and $\sigma_{ij} = \sigma_{ji}$. -/
theorem antitoneOn_totalEnergy (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, m i ≠ 0) (hc : ∀ i, 0 ≤ c i) (hσ : ∀ i j, σ i j = σ j i) :
    AntitoneOn (fun s ↦ totalEnergy m a σ (z s)) (Set.Ici 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht ↦ (hz.hasDerivAt_totalEnergy hm hσ ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hz.hasDerivAt_totalEnergy hm hσ
      (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hz.hasDerivAt_totalEnergy hm hσ (interior_subset ht)).deriv]
      linarith [Fintype.sum_nonneg fun i : Fin N ↦ mul_nonneg (hc i) (sq_nonneg ‖(z t).2 i‖)])

/-- Energy bound $E(z(t)) \le E(z_0)$ for all $t \ge 0$ along any global trajectory. -/
theorem totalEnergy_le_initial (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, m i ≠ 0) (hc : ∀ i, 0 ≤ c i) (hσ : ∀ i j, σ i j = σ j i)
    {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy m a σ (z t) ≤ totalEnergy m a σ z₀ := by
  simpa only [hz.apply_zero] using hz.antitoneOn_totalEnergy hm hc hσ le_rfl ht ht

/-- Integral energy dissipation identity
$\int_0^T \sum_{i=1}^N c_i \|v_i(t)\|^2\,dt = E(z_0) - E(z(T))$ for all $T \ge 0$. -/
theorem integral_dissipation_eq_totalEnergy_sub (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, m i ≠ 0) (hσ : ∀ i j, σ i j = σ j i) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, ∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2) =
      totalEnergy m a σ z₀ - totalEnergy m a σ (z T) := by
  have hd : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun s ↦ -totalEnergy m a σ (z s))
        (∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hT] at ht
    exact (hz.hasDerivAt_totalEnergy hm hσ ht.1).neg.congr_deriv (neg_neg _)
  have hcont : ContinuousOn (fun t ↦ ∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact fun t ht ↦ (continuousAt_sum fun i _ ↦
      continuousAt_const.mul
        (((hz.hasDerivAt_snd ht.1 i).continuousAt.norm).pow 2)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable, hz.apply_zero]
  ring

/-- Unconditional energy convergence and $L^2$ dissipation integrability on $(0, \infty)$:
along any global trajectory (without assuming bounded positions), $E(z(t))$ converges
monotonically to a finite limit $E_\infty \in [-a\binom{N}{2}, E(z_0)]$, the dissipation rate
$t \mapsto \sum_i c_i \|\mathbf{v}_i(t)\|^2$ is integrable on $(0, \infty)$, and its improper
integral equals $E(z_0) - E_\infty$. -/
theorem exists_tendsto_totalEnergy
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i) (ha : 0 ≤ a)
    (hσ : ∀ i j, σ i j = σ j i) :
    ∃ E_inf : ℝ,
      -a * (Nat.choose N 2 : ℝ) ≤ E_inf ∧
      E_inf ≤ totalEnergy m a σ z₀ ∧
      Tendsto (fun t ↦ totalEnergy m a σ (z t)) atTop (𝓝 E_inf) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, ∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2)
        atTop (𝓝 (totalEnergy m a σ z₀ - E_inf)) ∧
      IntegrableOn (fun t ↦ ∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), ∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2) =
        totalEnergy m a σ z₀ - E_inf := by
  let E_fun : ℝ → ℝ := fun t ↦ totalEnergy m a σ (z t)
  let D : ℝ → ℝ := fun t ↦ ∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2
  have hE_anti := hz.antitoneOn_totalEnergy (fun i ↦ (hm i).ne') hc hσ
  have hS_ne : (E_fun '' Set.Ici (0 : ℝ)).Nonempty := ⟨E_fun 0, 0, le_rfl, rfl⟩
  have hS_bdd : BddBelow (E_fun '' Set.Ici (0 : ℝ)) := ⟨-a * (Nat.choose N 2 : ℝ), by
    rintro _ ⟨t, _, rfl⟩; exact totalEnergy_ge_neg_mul_choose (fun i ↦ (hm i).le) ha σ (z t)⟩
  let E_inf : ℝ := sInf (E_fun '' Set.Ici (0 : ℝ))
  have hE_inf_ge : -a * (Nat.choose N 2 : ℝ) ≤ E_inf := le_csInf hS_ne fun _ ⟨t, _, ht⟩ ↦
    ht ▸ totalEnergy_ge_neg_mul_choose (fun i ↦ (hm i).le) ha σ (z t)
  have hE_inf_le0 : E_inf ≤ totalEnergy m a σ z₀ :=
    csInf_le hS_bdd ⟨0, le_rfl, by simp [E_fun, hz.apply_zero]⟩
  have hE_lim : Tendsto E_fun atTop (𝓝 E_inf) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT0, rfl⟩, hET⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right E_inf hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hT0.trans ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd ⟨t, ht0, rfl⟩))]
    linarith [hE_anti hT0 ht0 ht]
  have hInt_lim :
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, D t) atTop (𝓝 (totalEnergy m a σ z₀ - E_inf)) := by
    refine (tendsto_const_nhds.sub hE_lim).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (hz.integral_dissipation_eq_totalEnergy_sub (fun i ↦ (hm i).ne') hσ hT).symm
  have hD_cont : ContinuousOn D (Set.Ici 0) := fun t ht ↦ (continuousAt_sum fun i _ ↦
    continuousAt_const.mul (((hz.hasDerivAt_snd ht i).continuousAt.norm).pow 2)).continuousWithinAt
  have hD_nonneg : ∀ t : ℝ, 0 ≤ D t := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hc _) (sq_nonneg _)
  have hid : Tendsto (fun T : ℝ ↦ T) atTop atTop := tendsto_id
  have hD_int : IntegrableOn D (Set.Ioi 0) := integrableOn_Ioi_of_intervalIntegral_norm_tendsto
    (totalEnergy m a σ z₀ - E_inf) 0 (fun T ↦ ((hD_cont.mono
      Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) hid
    (by simpa only [Real.norm_of_nonneg (hD_nonneg _)] using hInt_lim)
  exact ⟨E_inf, hE_inf_ge, hE_inf_le0, hE_lim, hInt_lim, hD_int,
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hD_int hid) hInt_lim⟩

/-- For uniform strictly positive damping $c_i \equiv \gamma > 0$, the Euclidean $\ell^2$ squared
velocity norm $\|\mathbf{v}(t)\|_2^2 = \sum_{i=1}^N \|\mathbf{v}_i(t)\|^2$ is integrable on
$(0, \infty)$ with integral equal to $(E(z_0) - E_\infty) / \gamma$. -/
theorem integral_Ioi_sum_norm_vel_sq_eq
    {γ : ℝ} (hz : IsLJGlobalTrajectory m (fun _ ↦ γ) a σ z₀ z)
    (hm : ∀ i, 0 < m i) (hγ : 0 < γ) (ha : 0 ≤ a) (hσ : ∀ i j, σ i j = σ j i) :
    ∃ E_inf : ℝ,
      Tendsto (fun t ↦ totalEnergy m a σ (z t)) atTop (𝓝 E_inf) ∧
      IntegrableOn (fun t ↦ ∑ i : Fin N, ‖(z t).2 i‖ ^ 2) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), ∑ i : Fin N, ‖(z t).2 i‖ ^ 2) =
        (totalEnergy m a σ z₀ - E_inf) / γ := by
  obtain ⟨E_inf, _, _, hE_lim, _, hInt, hEq⟩ :=
    hz.exists_tendsto_totalEnergy hm (fun _ ↦ hγ.le) ha hσ
  have hfn : (fun t ↦ ∑ i : Fin N, ‖(z t).2 i‖ ^ 2) =
      fun t ↦ γ⁻¹ * ∑ i : Fin N, γ * ‖(z t).2 i‖ ^ 2 := by
    ext t; rw [← Finset.mul_sum, inv_mul_cancel_left₀ hγ.ne']
  exact ⟨E_inf, hE_lim, hfn ▸ hInt.const_mul γ⁻¹, by
    rw [hfn, MeasureTheory.integral_const_mul, hEq, div_eq_inv_mul]⟩

/-- Under uniform masses $m_i \equiv m_0 > 0$, uniform damping $c_i \equiv \gamma$, and symmetric
contact distances $\sigma_{ij} = \sigma_{ji}$, the total velocity sum decays exponentially:
$\sum_{i=1}^N \mathbf{v}_i(t) = e^{-(\gamma/m_0) t} \sum_{i=1}^N \mathbf{v}_i(0)$ for all
$t \ge 0$. -/
theorem sum_vel_eq_exp_smul_of_uniform
    {m₀ γ : ℝ} (hz : IsLJGlobalTrajectory (fun _ ↦ m₀) (fun _ ↦ γ) a σ z₀ z)
    (hm₀ : 0 < m₀) (hσ : ∀ i j, σ i j = σ j i) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i : Fin N, (z t).2 i) = Real.exp (-(γ / m₀) * t) • (∑ i : Fin N, z₀.2 i) := by
  let P : ℝ → AgentPos d := fun s ↦ ∑ i : Fin N, (z s).2 i
  have hP_deriv : ∀ s ≥ 0, HasDerivAt P ((-(γ / m₀)) • P s) s := fun s hs ↦ by
    refine (HasDerivAt.fun_sum fun i _ ↦ hz.hasDerivAt_snd hs i).congr_deriv ?_
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, sum_potentialGrad_eq_zero a hσ (z s).1,
      sub_zero, ← Finset.smul_sum, smul_smul]
    congr 1; field_simp [hm₀.ne']
  let g : ℝ → AgentPos d := fun s ↦ Real.exp ((γ / m₀) * s) • P s
  have hg_deriv : ∀ s ≥ 0, HasDerivAt g 0 s := fun s hs ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp ((γ / m₀) * r))
        (Real.exp ((γ / m₀) * s) * (γ / m₀)) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (γ / m₀)).exp
    refine (hexp.smul (hP_deriv s hs)).congr_deriv ?_
    rw [smul_smul, ← add_smul, show Real.exp ((γ / m₀) * s) * -(γ / m₀) +
      Real.exp ((γ / m₀) * s) * (γ / m₀) = 0 by ring, zero_smul]
  have hbd := ODE.norm_sub_le_integral_of_hasDerivAt (w := fun _ ↦ 0) ht continuousOn_const
    (fun s hs ↦ hg_deriv s hs.1) (fun _ _ ↦ by simp)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hbd
  have hg_eq : g t = ∑ i : Fin N, z₀.2 i := by
    simpa [g, P, hz.apply_zero] using
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _)))
  calc P t = (Real.exp (-(γ / m₀) * t) * Real.exp ((γ / m₀) * t)) • P t := by
        rw [← Real.exp_add, show -(γ / m₀) * t + (γ / m₀) * t = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (-(γ / m₀) * t) • (∑ i : Fin N, z₀.2 i) := by rw [mul_smul, ← hg_eq]

/-- Under uniform masses $m_i \equiv m_0 > 0$, uniform damping $c_i \equiv \gamma$, and symmetric
contact distances $\sigma_{ij} = \sigma_{ji}$, if the initial velocity sum vanishes
($\sum_{i=1}^N \mathbf{v}_i(0) = 0$), then the sum of agent positions (and hence the center of
mass) is conserved for all $t \ge 0$. -/
theorem sum_pos_eq_of_sum_vel_zero
    {m₀ γ : ℝ} (hz : IsLJGlobalTrajectory (fun _ ↦ m₀) (fun _ ↦ γ) a σ z₀ z)
    (hm₀ : 0 < m₀) (hσ : ∀ i j, σ i j = σ j i) (hP0 : ∑ i : Fin N, z₀.2 i = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i : Fin N, (z t).1 i) = ∑ i : Fin N, z₀.1 i := by
  let X : ℝ → AgentPos d := fun s ↦ ∑ i : Fin N, (z s).1 i
  have hX_deriv : ∀ s ≥ 0, HasDerivAt X 0 s := fun s hs ↦ by
    refine (HasDerivAt.fun_sum fun i _ ↦ hz.hasDerivAt_fst hs i).congr_deriv ?_
    rw [hz.sum_vel_eq_exp_smul_of_uniform hm₀ hσ hs, hP0, smul_zero]
  have hbd := ODE.norm_sub_le_integral_of_hasDerivAt (w := fun _ ↦ 0) ht continuousOn_const
    (fun s hs ↦ hX_deriv s hs.1) (fun _ _ ↦ by simp)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hbd
  simpa only [X, hz.apply_zero] using
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _)))

end IsLJGlobalTrajectory

/-- The sum of squared Euclidean agent velocity norms $\sum_{i=1}^N \|\mathbf{v}_i\|^2$ equals
the full Euclidean $\ell^2$ squared norm $\sum_{i=1}^N \sum_{k=1}^d v_{i,k}^2$ on
$(\mathbb{R}^d)^N$. -/
theorem sum_norm_vel_sq_eq_sum_sum_sq (v : Config N d) :
    ∑ i : Fin N, ‖v i‖ ^ 2 = ∑ i : Fin N, ∑ k : Fin d, (v i k) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- The range of `totalPotential a σ` on `Config N d` is bounded below by $-a\binom{N}{2}$ for
$a \ge 0$. -/
theorem bddBelow_range_totalPotential {a : ℝ} (ha : 0 ≤ a) (σ : Fin N → Fin N → ℝ) :
    BddBelow (Set.range (totalPotential a σ : Config N d → ℝ)) :=
  ⟨-a * (Nat.choose N 2 : ℝ), by rintro _ ⟨x, rfl⟩; exact totalPotential_ge_neg_mul_choose ha σ x⟩

/-- Global infimum lower bound $\inf_{\mathbf{x}} U(\mathbf{x}) \ge -a\binom{N}{2}$ for
$a \ge 0$. -/
theorem neg_mul_choose_le_sInf_range_totalPotential {a : ℝ} (ha : 0 ≤ a)
    (σ : Fin N → Fin N → ℝ) :
    -a * (Nat.choose N 2 : ℝ) ≤ sInf (Set.range (totalPotential a σ : Config N d → ℝ)) :=
  le_csInf ⟨totalPotential a σ (0 : Config N d), 0, rfl⟩
    (by rintro _ ⟨x, rfl⟩; exact totalPotential_ge_neg_mul_choose ha σ x)

/-- For $N = 2$ agents in $\mathbb{R}^d$ ($d \ge 1$) with $a \ge 0$ and $\sigma_{01} > 0$, the
global infimum of `totalPotential a σ` equals $-a = -a\binom{2}{2}$, achieved at separation
$r_{01} = 2^{1/6}\sigma_{01}$. -/
theorem sInf_range_totalPotential_two (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a)
    {σ : Fin 2 → Fin 2 → ℝ} (hσ : 0 < σ 0 1) :
    sInf (Set.range (totalPotential a σ : Config 2 d → ℝ)) = -a * (Nat.choose 2 2 : ℝ) := by
  refine le_antisymm ?_ (neg_mul_choose_le_sInf_range_totalPotential ha σ)
  let x : Config 2 d := fun i ↦
    if i = 0 then 0 else EuclideanSpace.single ⟨0, by omega⟩ (ljEquilibriumDist (σ 0 1))
  have hr_pos : 0 < ljEquilibriumDist (σ 0 1) := ljEquilibriumDist_pos hσ
  have hdist : pairDist x 0 1 = ljEquilibriumDist (σ 0 1) := by
    rw [pairDist_def, show x 0 = 0 from rfl,
      show x 1 = EuclideanSpace.single ⟨0, by omega⟩ (ljEquilibriumDist (σ 0 1)) from rfl,
      zero_sub, norm_neg, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hU : totalPotential a σ x = -a * (Nat.choose 2 2 : ℝ) := by
    rw [totalPotential_def, show upperPairs 2 = {(0, 1)} by decide, Finset.sum_singleton, hdist,
      ljPairPotential_equilibrium a hσ]
    norm_num
  rw [← hU]
  exact csInf_le (bddBelow_range_totalPotential ha σ) ⟨x, rfl⟩

/-- Uniform kinetic energy bound $E_K(\mathbf{v}) \le E_0 + a\binom{N}{2}$ on the energy sublevel
set $E(\mathbf{x}, \mathbf{v}) \le E_0$ for $a \ge 0$ (with the sign correction
$+a\binom{N}{2}$). -/
theorem kineticEnergy_le_of_totalEnergy_le {m : Fin N → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (σ : Fin N → Fin N → ℝ) {z : PhaseState N d} {E₀ : ℝ}
    (hE : totalEnergy m a σ z ≤ E₀) :
    kineticEnergy m z.2 ≤ E₀ + a * (Nat.choose N 2 : ℝ) := by
  rw [totalEnergy_def] at hE; linarith [totalPotential_ge_neg_mul_choose ha σ z.1]

/-- Uniform agent velocity squared bound
$\|\mathbf{v}_i\|^2 \le \frac{2}{m_i}(E_0 + a\binom{N}{2})$ on the energy sublevel set
$E(\mathbf{x}, \mathbf{v}) \le E_0$ for $m_i > 0$ and $a \ge 0$ (with the sign correction
$+a\binom{N}{2}$). -/
theorem norm_velocity_sq_le_of_totalEnergy_le {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {a : ℝ} (ha : 0 ≤ a) (σ : Fin N → Fin N → ℝ) {z : PhaseState N d} {E₀ : ℝ}
    (hE : totalEnergy m a σ z ≤ E₀) (i : Fin N) :
    ‖z.2 i‖ ^ 2 ≤ (2 / m i) * (E₀ + a * (Nat.choose N 2 : ℝ)) := by
  have hK := kineticEnergy_le_of_totalEnergy_le ha σ hE
  have hsingle := Finset.single_le_sum (f := fun j : Fin N ↦ m j * ‖z.2 j‖ ^ 2)
    (fun j _ ↦ mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i)
  rw [kineticEnergy_def] at hK
  have hdiv := (le_div_iff₀' (hm i)).mpr (by linarith [hsingle] :
    m i * ‖z.2 i‖ ^ 2 ≤ 2 * (E₀ + a * (Nat.choose N 2 : ℝ)))
  linarith [show 2 * (E₀ + a * (Nat.choose N 2 : ℝ)) / m i =
    (2 / m i) * (E₀ + a * (Nat.choose N 2 : ℝ)) by ring]

/-- Uniform agent velocity norm bound from an arbitrary potential lower bound
$U(\mathbf{x}) \ge -a_{\mathrm{lb}}\binom{N}{2}$ and sublevel condition
$E(\mathbf{x}, \mathbf{v}) \le E_0$. -/
lemma norm_vel_le_of_totalEnergy_le {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (a : ℝ) {a_lb : ℝ} (ha_lb : 0 ≤ a_lb) (σ : Fin N → Fin N → ℝ)
    (hU_lb : ∀ x : Config N d, -a_lb * (Nat.choose N 2 : ℝ) ≤ totalPotential a σ x)
    {z : PhaseState N d} {E₀ : ℝ} (hE : totalEnergy m a σ z ≤ E₀) (i : Fin N) :
    ‖z.2 i‖ ≤
      Real.sqrt (2 * (|E₀| + a_lb * (Nat.choose N 2 : ℝ) + 1) * (1 + ∑ j : Fin N, (m j)⁻¹)) := by
  let S_inv : ℝ := 1 + ∑ j : Fin N, (m j)⁻¹
  have : 0 < S_inv :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ (inv_pos.mpr (hm j)).le)
  let B_v : ℝ := Real.sqrt (2 * (|E₀| + a_lb * (Nat.choose N 2 : ℝ) + 1) * S_inv)
  have hB_pos : 0 < B_v := Real.sqrt_pos.mpr (by positivity)
  have hK_le : kineticEnergy m z.2 ≤ E₀ + a_lb * (Nat.choose N 2 : ℝ) := by
    rw [totalEnergy_def] at hE; linarith [hU_lb z.1]
  have hsq : ‖z.2 i‖ ^ 2 ≤ 2 * (E₀ + a_lb * (Nat.choose N 2 : ℝ)) * (m i)⁻¹ := by
    have hsingle := Finset.single_le_sum (f := fun j : Fin N ↦ m j * ‖z.2 j‖ ^ 2)
      (fun j _ ↦ mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i)
    rw [kineticEnergy_def] at hK_le
    have hdiv := (le_div_iff₀' (hm i)).mpr (by linarith [hsingle] :
      m i * ‖z.2 i‖ ^ 2 ≤ 2 * (E₀ + a_lb * (Nat.choose N 2 : ℝ)))
    linarith [show 2 * (E₀ + a_lb * (Nat.choose N 2 : ℝ)) / m i =
      2 * (E₀ + a_lb * (Nat.choose N 2 : ℝ)) * (m i)⁻¹ by ring]
  have hmi_le : (m i)⁻¹ ≤ S_inv := by
    have h1 := Finset.single_le_sum (f := fun j : Fin N ↦ (m j)⁻¹)
      (fun j _ ↦ (inv_pos.mpr (hm j)).le) (Finset.mem_univ i)
    dsimp only [S_inv]; linarith [h1]
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hB_pos.le ?_
  rw [Real.sq_sqrt (by positivity)]
  exact hsq.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [le_abs_self E₀]) zero_le_two)
    hmi_le (inv_pos.mpr (hm i)).le (by positivity))

/-- Along any global trajectory, the kinetic energy satisfies
$E_K(\mathbf{v}(t)) \le E(\mathbf{z}_0) + a\binom{N}{2}$ for all $t \ge 0$. -/
theorem IsLJGlobalTrajectory.kineticEnergy_le_initial_add_choose
    {m c : Fin N → ℝ} {a : ℝ} {σ : Fin N → Fin N → ℝ} {z₀ : PhaseState N d}
    {z : ℝ → PhaseState N d} (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, m i ≠ 0) (hc : ∀ i, 0 ≤ c i) (ha : 0 ≤ a) (hσ : ∀ i j, σ i j = σ j i)
    {t : ℝ} (ht : 0 ≤ t) :
    kineticEnergy m (z t).2 ≤ totalEnergy m a σ z₀ + a * (Nat.choose N 2 : ℝ) :=
  kineticEnergy_le_of_totalEnergy_le ha σ (hz.totalEnergy_le_initial hm hc hσ ht)

/-- Along any global trajectory, each agent's squared velocity satisfies
$\|\mathbf{v}_i(t)\|^2 \le \frac{2}{m_i}(E(\mathbf{z}_0) + a\binom{N}{2})$ for all $t \ge 0$. -/
theorem IsLJGlobalTrajectory.norm_velocity_sq_le_initial_add_choose
    {m c : Fin N → ℝ} {a : ℝ} {σ : Fin N → Fin N → ℝ} {z₀ : PhaseState N d}
    {z : ℝ → PhaseState N d} (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i) (ha : 0 ≤ a) (hσ : ∀ i j, σ i j = σ j i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    ‖(z t).2 i‖ ^ 2 ≤ (2 / m i) * (totalEnergy m a σ z₀ + a * (Nat.choose N 2 : ℝ)) :=
  norm_velocity_sq_le_of_totalEnergy_le hm ha σ
    (hz.totalEnergy_le_initial (fun j ↦ (hm j).ne') hc hσ ht) i

/-- **Counterexample to the unedited sign in the energy-sublevel velocity bounds**:
For $N = 2$ planar agents in $\mathbb{R}^2$ ($d = 2$) with unit masses $m_i = 1$, potential depth
$a = 1$, and bubble radii $q_i = 1$ ($\sigma_{ij} = (q_i + q_j)/2 = 1$), placed at rest
($\mathbf{v}_0 = 0$) at the equilibrium separation $r_{12} = 2^{1/6}$, the initial energy is
$E_0 = -1 = -a\binom{2}{2}$ and the kinetic energy is $E_K(\mathbf{v}_0) = 0$. The unedited upper
bound $E_0 - a\binom{2}{2} = -2 < 0$ is strictly negative, so
$E_K(\mathbf{v}_0) \le E_0 - a\binom{2}{2}$ fails, whereas the sign-repaired bound
$E_K(\mathbf{v}_0) \le E_0 + a\binom{2}{2} = 0$ holds with equality. -/
theorem errata_eq27_eq28_unedited_sign_counterexample :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let a : ℝ := 1
    let σ : Fin 2 → Fin 2 → ℝ := sigmaPair (fun _ : Fin 2 ↦ (1 : ℝ))
    let x₀ : Config 2 2 := fun i ↦
      if i = 0 then 0 else EuclideanSpace.single (0 : Fin 2) (ljEquilibriumDist 1)
    let z₀ : PhaseState 2 2 := (x₀, 0)
    let E₀ : ℝ := totalEnergy m a σ z₀
    (∀ i, 0 < m i) ∧ 0 < a ∧ IsCollisionFreeConfig z₀.1 ∧ E₀ = -1 ∧
      ¬ (kineticEnergy m z₀.2 ≤ E₀ - a * (Nat.choose 2 2 : ℝ)) ∧
      ¬ (‖z₀.2 0‖ ^ 2 ≤ (2 / m 0) * (E₀ - a * (Nat.choose 2 2 : ℝ))) ∧
      kineticEnergy m z₀.2 ≤ E₀ + a * (Nat.choose 2 2 : ℝ) := by
  intro m a σ x₀ z₀ E₀
  have hσ01 : σ 0 1 = 1 := by simp only [σ, sigmaPair_def]; norm_num
  have hr_pos : 0 < ljEquilibriumDist 1 := ljEquilibriumDist_pos zero_lt_one
  have hdist01 : pairDist x₀ 0 1 = ljEquilibriumDist 1 := by
    rw [pairDist_def, show x₀ 0 = 0 from rfl,
      show x₀ 1 = EuclideanSpace.single (0 : Fin 2) (ljEquilibriumDist 1) from rfl,
      zero_sub, norm_neg, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hcf : IsCollisionFreeConfig x₀ := fun i j hij ↦ by
    rw [← pairDist_pos_iff]; fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim
            | (change 0 < pairDist x₀ 0 1; rw [hdist01]; exact hr_pos)
            | (change 0 < pairDist x₀ 1 0; rw [pairDist_comm, hdist01]; exact hr_pos)
  have hU0 : totalPotential a σ x₀ = -1 := by
    rw [totalPotential_def, show upperPairs 2 = {(0, 1)} by decide, Finset.sum_singleton, hσ01,
      hdist01]
    exact ljPairPotential_equilibrium 1 zero_lt_one
  have hE0 : E₀ = -1 := by
    dsimp only [E₀, z₀]; rw [totalEnergy_def, kineticEnergy_zero, zero_add, hU0]
  refine ⟨fun _ ↦ zero_lt_one, zero_lt_one, hcf, hE0, ?_, ?_, ?_⟩
  · rw [show z₀.2 = 0 from rfl, kineticEnergy_zero, hE0]; norm_num
  · rw [show z₀.2 = 0 from rfl, Pi.zero_apply, norm_zero, hE0]; dsimp only [m, a]; norm_num
  · exact kineticEnergy_le_of_totalEnergy_le zero_le_one σ le_rfl

/-- Uniform pairwise collision avoidance $r_{ij}(t) \ge r_{\min} > 0$ along any global trajectory
of the damped multi-agent Lennard-Jones system. -/
theorem IsLJGlobalTrajectory.collisionLowerBound_le_pairDist
    {m c : Fin N → ℝ} {a σ_min : ℝ} {σ : Fin N → Fin N → ℝ} {z₀ : PhaseState N d}
    {z : ℝ → PhaseState N d} (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i) (ha : 0 < a) (hσ_min : 0 < σ_min)
    (hσ_symm : ∀ i j, σ i j = σ j i) (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {t : ℝ} (ht : 0 ≤ t) {i j : Fin N} (hij : i ≠ j) :
    collisionLowerBound N a σ_min (totalEnergy m a σ z₀) ≤ pairDist (z t).1 i j :=
  Papers.arxiv_2605_01161.collisionLowerBound_le_pairDist
    (fun k ↦ (hm k).le) ha hσ_min hσ_ge (hz.isCollisionFreeConfig ht)
    (hz.totalEnergy_le_initial (fun k ↦ (hm k).ne') hc hσ_symm ht) hij

/-- **Unconditional asymptotic velocity decay**: along any global trajectory of the damped
multi-agent Lennard-Jones system with $N \ge 2$, $m_i > 0$, $c_i > 0$, $a > 0$, and symmetric
interaction scales $\sigma_{ij} = \sigma_{ji} \ge \sigma_{\min} > 0$, the velocity vector
satisfies $\lim_{t \to \infty} \mathbf{v}(t) = 0$ without assuming bounded agent positions. -/
theorem IsLJGlobalTrajectory.tendsto_velocity_zero (hN : 2 ≤ N)
    {m c : Fin N → ℝ} {a σ_min : ℝ} {σ : Fin N → Fin N → ℝ}
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i) (ha : 0 < a) (hσ_min : 0 < σ_min)
    (hσ_symm : ∀ i j, σ i j = σ j i) (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j) :
    Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hc i
  have hc_min_le : ∀ i : Fin N, c_min ≤ c i := fun i ↦ Finset.inf'_le c (Finset.mem_univ i)
  let E₀ : ℝ := totalEnergy m a σ z₀
  let r_min : ℝ := collisionLowerBound N a σ_min E₀
  have hr_min_pos : 0 < r_min := collisionLowerBound_pos hN (fun i ↦ (hm i).le) ha hσ_min σ le_rfl
  let σ_max : ℝ := σ_min + ∑ i : Fin N, ∑ j : Fin N, |σ i j|
  have hσ_max_pos : 0 < σ_max := add_pos_of_pos_of_nonneg hσ_min
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hσ_pos : ∀ i j : Fin N, i ≠ j → 0 < σ i j := fun i j hij ↦ hσ_min.trans_le (hσ_ge i j hij)
  have hσ_le : ∀ i j : Fin N, i ≠ j → σ i j ≤ σ_max := fun i j _ ↦ by
    have h1 := Finset.single_le_sum (f := fun k ↦ |σ i k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun l ↦ ∑ k : Fin N, |σ l k|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [h1, h2, le_abs_self (σ i j)]
  let B_G : ℝ := (N : ℝ) * (24 * a * (2 * σ_max ^ 12 / r_min ^ 13 + σ_max ^ 6 / r_min ^ 7))
  have hgrad_le : ∀ t ≥ 0, ∀ i : Fin N, ‖potentialGrad a σ (z t).1 i‖ ≤ B_G := fun t ht i ↦
    norm_potentialGrad_apply_le_of_pairDist_ge ha hσ_max_pos hr_min_pos hσ_pos hσ_le
      (fun j k hjk ↦ hz.collisionLowerBound_le_pairDist hm (fun l ↦ (hc l).le)
        ha hσ_min hσ_symm hσ_ge ht hjk) i
  let B_v : ℝ :=
    Real.sqrt (2 * (|E₀| + a * (Nat.choose N 2 : ℝ) + 1) * (1 + ∑ j : Fin N, (m j)⁻¹))
  have : 0 < 1 + ∑ j : Fin N, (m j)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ (inv_pos.mpr (hm j)).le)
  have hB_v_pos : 0 < B_v := Real.sqrt_pos.mpr (by positivity)
  have hv_le : ∀ t ≥ 0, ∀ i : Fin N, ‖(z t).2 i‖ ≤ B_v := fun t ht i ↦
    norm_vel_le_of_totalEnergy_le hm a ha.le σ (totalPotential_ge_neg_mul_choose ha.le σ)
      (hz.totalEnergy_le_initial (fun j ↦ (hm j).ne') (fun j ↦ (hc j).le) hσ_symm ht) i
  let F : ℝ → ℝ := fun t ↦ totalEnergy m a σ (z t)
  let F' : ℝ → ℝ := fun t ↦ -∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2
  let u : ℝ → ℝ := fun t ↦ ∑ i : Fin N, ‖(z t).2 i‖ ^ 2
  let u' : ℝ → ℝ := fun t ↦
    ∑ i : Fin N, 2 * ⟪(z t).2 i, (m i)⁻¹ • (-c i • (z t).2 i - potentialGrad a σ (z t).1 i)⟫_ℝ
  have hF'_le : ∀ t ≥ 0, F' t ≤ -c_min * u t := fun t _ ↦ by
    dsimp only [F', u]; rw [neg_mul, neg_le_neg_iff, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc_min_le i) (sq_nonneg _)
  have hu_deriv : ∀ t ≥ 0, HasDerivAt u (u' t) t := fun t ht ↦ HasDerivAt.fun_sum fun i _ ↦ by
    have hinner := HasDerivAt.inner ℝ (hz.hasDerivAt_snd ht i) (hz.hasDerivAt_snd ht i)
    rw [real_inner_comm ((z t).2 i), ← two_mul] at hinner
    simpa only [real_inner_self_eq_norm_sq] using hinner
  let M_u : ℝ := ∑ i : Fin N, 2 * B_v * (m i)⁻¹ * (c i * B_v + B_G) + 1
  have hM_u_pos : 0 < M_u := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ by
    have := hm i; have := hc i; positivity) zero_lt_one
  have hu'_bd : ∀ t ≥ 0, |u' t| ≤ M_u := fun t ht ↦ by
    have hsum_le : |u' t| ≤ ∑ i : Fin N, 2 * B_v * (m i)⁻¹ * (c i * B_v + B_G) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hmi := hm i; have hci := hc i; rw [abs_mul, abs_of_pos zero_lt_two]
      have hcs := abs_real_inner_le_norm ((z t).2 i)
        ((m i)⁻¹ • (-c i • (z t).2 i - potentialGrad a σ (z t).1 i))
      have hnorm_acc : ‖(m i)⁻¹ • (-c i • (z t).2 i - potentialGrad a σ (z t).1 i)‖ ≤
          (m i)⁻¹ * (c i * B_v + B_G) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmi)]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (inv_pos.mpr hmi).le
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hci]
        exact add_le_add (mul_le_mul_of_nonneg_left (hv_le t ht i) hci.le) (hgrad_le t ht i)
      linarith [(mul_le_mul_of_nonneg_left hcs zero_le_two).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (hv_le t ht i) hnorm_acc (norm_nonneg _) hB_v_pos.le) zero_le_two)]
    linarith [hsum_le]
  have hu_lim : Tendsto u atTop (𝓝 0) := (ODE.tendsto_zero_of_hasDerivAt_le_neg_mul hc_min_pos
    hM_u_pos (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    (fun t _ ↦ totalEnergy_ge_neg_mul_choose (fun i ↦ (hm i).le) ha.le σ (z t))
    (fun t ht ↦ hz.hasDerivAt_totalEnergy (fun i ↦ (hm i).ne') hσ_symm ht)
    hF'_le hu_deriv hu'_bd).2
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (u t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hu_lim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsqrt
  rw [← Real.sqrt_sq (norm_nonneg ((z t).2 i))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin N ↦ ‖(z t).2 j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

end GlobalWellPosedness

end Papers.arxiv_2605_01161

end
