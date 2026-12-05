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
public import PaperLib.Analysis.ODE.HarauxJendoubi
public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import Papers.arxiv_2605_01161.Potential
public import Papers.arxiv_2605_01161.Trajectories
public import Papers.arxiv_2605_01161.WellPosedness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# LaSalle Invariance and Pointwise Equilibrium Convergence (Section III)

Formalizes Section III of Ban, Djouadi, and Tomsovic (`arXiv:2605.01161v1`) under standard Lean
axioms: sublevel sets (`energySublevelSet`, `not_isCompact_energySublevelSet`), zero-dissipation
invariance (`zeroDissipationSet`, `largestInvariantSubset_zeroDissipationSet_eq_equilibriumSet`,
`not_invariant_zeroDissipationSet`), translation orbits (`translationOrbit`, `centerOfMass`,
`centeredConfig`, `not_mem_equilibriumSet_arbitrary_shift`), and Theorem III.1 convergence
(`theorem_Th1_convergence_to_equilibrium`, `theorem_Th1_of_isBounded`, `theorem_Th1_of_pos_contact`,
`theorem_Th1_of_sigmaPair`, `theorem_Th1_trivial`, `theorem_Th1_convergence_modulo_translations`).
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

/-! ### 2. LaSalle Invariance and Equilibrium Convergence -/

section LaSalleAndTheorem1

variable {N d : ℕ}

/-- Collision-free energy sublevel set
$\Omega_0 = \{(\mathbf{x}, \mathbf{v}) \in \Omega_{\mathrm{cf}} : E(\mathbf{x}, \mathbf{v}) \le
E_0\}$. -/
def energySublevelSet (m : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ) (E₀ : ℝ) :
    Set (PhaseState N d) :=
  {z ∈ collisionFreePhaseSet N d | totalEnergy m a σ z ≤ E₀}

/-- Definitional equality for `energySublevelSet`. -/
lemma energySublevelSet_def (m : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ) (E₀ : ℝ) :
    energySublevelSet (d := d) m a σ E₀ =
      {z ∈ collisionFreePhaseSet N d | totalEnergy m a σ z ≤ E₀} := rfl

/-- Membership characterization for `energySublevelSet`. -/
@[simp, grind =]
lemma mem_energySublevelSet_iff {m : Fin N → ℝ} {a : ℝ} {σ : Fin N → Fin N → ℝ}
    {E₀ : ℝ} {z : PhaseState N d} :
    z ∈ energySublevelSet m a σ E₀ ↔
      IsCollisionFreeConfig z.1 ∧ totalEnergy m a σ z ≤ E₀ := Iff.rfl

/-- Positive invariance of `energySublevelSet` along any global trajectory. -/
theorem IsLJGlobalTrajectory.mem_energySublevelSet
    {m c : Fin N → ℝ} {a : ℝ} {σ : Fin N → Fin N → ℝ} {z₀ : PhaseState N d}
    {z : ℝ → PhaseState N d} (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, m i ≠ 0) (hc : ∀ i, 0 ≤ c i) (hσ : ∀ i j, σ i j = σ j i)
    {t : ℝ} (ht : 0 ≤ t) :
    z t ∈ energySublevelSet m a σ (totalEnergy m a σ z₀) :=
  ⟨hz.isCollisionFreeConfig ht, hz.totalEnergy_le_initial hm hc hσ ht⟩

/-- Uniform spatial translation preserves `totalEnergy`. -/
@[simp, grind =]
theorem totalEnergy_translateConfig (m : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (u : AgentPos d) (z : PhaseState N d) :
    totalEnergy m a σ (translateConfig u z.1, z.2) = totalEnergy m a σ z := by
  simp [totalEnergy_def, totalPotential_translateConfig]

/-- Uniform spatial translation preserves `energySublevelSet`. -/
theorem mem_energySublevelSet_translateConfig_iff (m : Fin N → ℝ) (a : ℝ)
    (σ : Fin N → Fin N → ℝ) (E₀ : ℝ) (u : AgentPos d) (z : PhaseState N d) :
    (translateConfig u z.1, z.2) ∈ energySublevelSet m a σ E₀ ↔
      z ∈ energySublevelSet m a σ E₀ := by
  simp [energySublevelSet]

/-- For $N \ge 1$ and $d \ge 1$, any nonempty energy sublevel set $\Omega_0$ is non-compact
because uniform spatial translations $(\mathbf{x} + \mathbf{c}\mathbf{1}_N, \mathbf{v})$ remain
in $\Omega_0$ with arbitrarily large norm. -/
theorem not_isCompact_energySublevelSet (hN : 1 ≤ N) (hd : 1 ≤ d)
    {m : Fin N → ℝ} {a : ℝ} {σ : Fin N → Fin N → ℝ} {E₀ : ℝ}
    {z₀ : PhaseState N d} (hz₀ : z₀ ∈ energySublevelSet m a σ E₀) :
    ¬ IsCompact (energySublevelSet (d := d) m a σ E₀) := by
  intro hcomp
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : PhaseState N d)
  let i₀ : Fin N := ⟨0, by omega⟩
  let k₀ : Fin d := ⟨0, by omega⟩
  let M : ℝ := max R 0 + ‖z₀.1 i₀‖ + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max R 0 := le_max_right _ _
    positivity
  let u : AgentPos d := EuclideanSpace.single k₀ M
  have hu_norm : ‖u‖ = M := by
    dsimp only [u]
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hM_pos]
  have hmem : (translateConfig u z₀.1, z₀.2) ∈ energySublevelSet m a σ E₀ :=
    (mem_energySublevelSet_translateConfig_iff m a σ E₀ u z₀).mpr hz₀
  have hball := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hball
  have hle_R : ‖translateConfig u z₀.1 i₀‖ ≤ R :=
    (norm_le_pi_norm (translateConfig u z₀.1) i₀).trans ((le_max_left _ _).trans hball)
  have hrev : M - ‖z₀.1 i₀‖ ≤ ‖translateConfig u z₀.1 i₀‖ := by
    rw [translateConfig_apply, add_comm, ← hu_norm]
    have htri := norm_sub_le (u + z₀.1 i₀) (z₀.1 i₀)
    rw [add_sub_cancel_right] at htri
    linarith
  have : R ≤ max R 0 := le_max_left _ _
  dsimp only [M] at hrev
  linarith

/-- Zero-dissipation phase set $\Omega_1 = \{(\mathbf{x}, \mathbf{v}) \in \Omega_{\mathrm{cf}} :
\mathbf{v} = 0\}$ where $\dot{E}(\mathbf{x}, \mathbf{v}) = 0$. -/
def zeroDissipationSet (N d : ℕ) : Set (PhaseState N d) :=
  {z ∈ collisionFreePhaseSet N d | z.2 = 0}

/-- Definitional equality for `zeroDissipationSet`. -/
lemma zeroDissipationSet_def (N d : ℕ) :
    zeroDissipationSet N d = {z ∈ collisionFreePhaseSet N d | z.2 = 0} := rfl

/-- Membership characterization for `zeroDissipationSet`. -/
@[simp, grind =]
lemma mem_zeroDissipationSet_iff {z : PhaseState N d} :
    z ∈ zeroDissipationSet N d ↔ IsCollisionFreeConfig z.1 ∧ z.2 = 0 := Iff.rfl

/-- For strictly positive damping coefficients $c_i > 0$, the instantaneous energy dissipation rate
$-\sum_{i=1}^N c_i \|\mathbf{v}_i\|^2$ vanishes on $\Omega_{\mathrm{cf}}$ if and only if the state
lies in $\Omega_1$ (`zeroDissipationSet N d`). -/
theorem dissipation_eq_zero_iff_mem_zeroDissipationSet {c : Fin N → ℝ} (hc : ∀ i, 0 < c i)
    {z : PhaseState N d} (hz : IsCollisionFreeConfig z.1) :
    -∑ i : Fin N, c i * ‖z.2 i‖ ^ 2 = 0 ↔ z ∈ zeroDissipationSet N d := by
  rw [neg_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hc i).le (sq_nonneg _)),
    mem_zeroDissipationSet_iff, and_iff_right hz]
  simp only [Finset.mem_univ, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, forall_true_left,
    funext_iff, Pi.zero_apply]
  exact forall_congr' fun i ↦ or_iff_right (hc i).ne'

/-- If $\mathbf{z} = (\mathbf{x}, 0) \in \Omega_1$ has non-vanishing potential gradient
$\nabla U(\mathbf{x}) \ne 0$, then for $m_i > 0$ the state-space vector field does not vanish at
$\mathbf{z}$ ($\dot{\mathbf{v}}_i = -m_i^{-1}\nabla_{\mathbf{x}_i} U(\mathbf{x}) \ne 0$), so
$\Omega_1 \setminus \Omega_e$ contains no equilibrium trajectories. -/
theorem ljStateVectorField_ne_zero_of_mem_zeroDissipationSet_of_potentialGrad_ne_zero
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) (c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ)
    {z : PhaseState N d} (hz : z ∈ zeroDissipationSet N d)
    (hgrad : potentialGrad a σ z.1 ≠ 0) :
    ljStateVectorField m c a σ z ≠ 0 := by
  intro hzero
  apply hgrad
  ext i : 1
  have h2 : (ljStateVectorField m c a σ z).2 i = 0 := by
    rw [hzero]; rfl
  rw [ljStateVectorField_snd, hz.2, Pi.zero_apply, smul_zero, zero_sub,
    smul_neg, neg_eq_zero, smul_eq_zero] at h2
  exact (h2.resolve_left (inv_ne_zero (hm i).ne')).trans rfl

/-- The equilibrium set $\Omega_e$ is precisely the subset of the zero-dissipation set $\Omega_1$
where the state-space vector field vanishes. -/
theorem equilibriumSet_eq_zeroDissipationSet_inter_ker {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (c : Fin N → ℝ) (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    equilibriumSet (d := d) a σ =
      {z ∈ zeroDissipationSet N d | ljStateVectorField m c a σ z = 0} := by
  ext z
  simp only [mem_equilibriumSet_iff, mem_zeroDissipationSet_iff]
  refine ⟨fun ⟨hcf, hv, hg⟩ ↦ ⟨⟨hcf, hv⟩,
      ljStateVectorField_eq_zero_of_mem_equilibriumSet m c ⟨hcf, hv, hg⟩⟩,
    fun ⟨⟨hcf, hv⟩, hvf⟩ ↦ ⟨hcf, hv, ?_⟩⟩
  by_contra hg
  exact ljStateVectorField_ne_zero_of_mem_zeroDissipationSet_of_potentialGrad_ne_zero
    hm c a σ ⟨hcf, hv⟩ hg hvf

/-- Any global forward trajectory remaining inside the zero-dissipation set $\Omega_1$ for all
$t \ge 0$ is constant and starts at an equilibrium point $z_0 \in \Omega_e$. -/
theorem mem_equilibriumSet_of_isLJGlobalTrajectory_mem_zeroDissipationSet
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) {a : ℝ} {σ : Fin N → Fin N → ℝ}
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hΩ₁ : ∀ t ≥ 0, z t ∈ zeroDissipationSet N d) :
    z₀ ∈ equilibriumSet a σ ∧ ∀ t ≥ 0, z t = z₀ := by
  have hz₀_Ω₁ : z₀ ∈ zeroDissipationSet N d := by
    simpa only [hz.apply_zero] using hΩ₁ 0 le_rfl
  have hz_const : ∀ t ≥ 0, z t = z₀ := fun t ht ↦ by
    refine Prod.ext ?_ ?_
    · ext i : 1
      have hbd := ODE.norm_sub_le_integral_of_hasDerivAt (w := fun _ ↦ 0) ht continuousOn_const
        (fun s hs ↦ by
          have hd := hz.hasDerivAt_fst hs.1 i
          rw [(hΩ₁ s hs.1).2, Pi.zero_apply] at hd
          exact hd)
        (fun _ _ ↦ by simp)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hbd
      have heq : (z t).1 i = (z 0).1 i :=
        sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _)))
      simpa only [hz.apply_zero] using heq
    · rw [(hΩ₁ t ht).2, hz₀_Ω₁.2]
  have hgrad0 : potentialGrad a σ z₀.1 = 0 := by
    ext i : 1
    have hvel_const : HasDerivAt (fun s ↦ (z s).2 i) 0 1 := by
      refine (hasDerivAt_const (1 : ℝ) (0 : AgentPos d)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
      rw [(hΩ₁ s hs.le).2, Pi.zero_apply]
    have hvel_ode := hz.hasDerivAt_snd zero_le_one i
    have hzero : (m i)⁻¹ • (-c i • (z 1).2 i - potentialGrad a σ (z 1).1 i) = 0 :=
      hvel_ode.unique hvel_const
    rw [hz_const 1 zero_le_one, hz₀_Ω₁.2, Pi.zero_apply, smul_zero, zero_sub,
      smul_neg, neg_eq_zero, smul_eq_zero] at hzero
    exact hzero.resolve_left (inv_ne_zero (hm i).ne')
  exact ⟨⟨hz₀_Ω₁.1, hz₀_Ω₁.2, hgrad0⟩, hz_const⟩

/-- The largest positively invariant subset of the zero-dissipation set $\Omega_1$ under global
forward trajectories of the damped Lennard-Jones system is precisely the equilibrium set
$\Omega_e$. -/
theorem largestInvariantSubset_zeroDissipationSet_eq_equilibriumSet
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    {z₀ : PhaseState N d | ∃ z : ℝ → PhaseState N d,
      IsLJGlobalTrajectory m c a σ z₀ z ∧ ∀ t ≥ 0, z t ∈ zeroDissipationSet N d} =
      equilibriumSet (d := d) a σ := by
  ext z₀
  refine ⟨fun ⟨_, hz, hΩ₁⟩ ↦
      (mem_equilibriumSet_of_isLJGlobalTrajectory_mem_zeroDissipationSet hm hz hΩ₁).1,
    fun hz₀ ↦ ⟨fun _ ↦ z₀, ⟨rfl, fun _ _ ↦ hz₀.1, fun t _ ↦ ?_⟩, fun _ _ ↦ ⟨hz₀.1, hz₀.2.1⟩⟩⟩
  rw [ljStateVectorField_eq_zero_of_mem_equilibriumSet m c hz₀]
  exact hasDerivAt_const t z₀

/-- Compact collision-free configuration trapping lemma: along any global trajectory whose agent
positions are bounded ($\|\mathbf{x}(t)\| \le R_x$ for all $t \ge 0$), the trajectory's
configuration component $\mathbf{x}(t)$ is confined for all $t \ge 0$ to a compact subset
$K_x \subseteq \mathrm{collisionFreeSet}\, N\, d$. -/
theorem IsLJGlobalTrajectory.exists_isCompact_subset_collisionFreeSet_of_bounded
    (hN : 2 ≤ N) {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    ∃ K_x : Set (Config N d),
      IsCompact K_x ∧ K_x ⊆ collisionFreeSet N d ∧ ∀ t ≥ 0, (z t).1 ∈ K_x := by
  let E₀ : ℝ := totalEnergy m a σ z₀
  let r_min : ℝ := collisionLowerBound N a σ_min E₀
  have hr_min_pos : 0 < r_min :=
    collisionLowerBound_pos hN (fun i ↦ (hm i).le) ha hσ_min σ (le_rfl : totalEnergy m a σ z₀ ≤ E₀)
  let K_x : Set (Config N d) :=
    Metric.closedBall 0 R_x ∩
      {x : Config N d | ∀ i j : Fin N, i ≠ j → r_min ≤ pairDist x i j}
  have hK_closed : IsClosed K_x := by
    refine isClosed_closedBall.inter ?_
    have h_eq : {x : Config N d | ∀ i j : Fin N, i ≠ j → r_min ≤ pairDist x i j} =
        ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j),
          {x : Config N d | r_min ≤ pairDist x i j} := by
      ext x; simp
    rw [h_eq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    have hcont_pd : Continuous (fun x : Config N d ↦ pairDist x i j) := by
      simp only [pairDist_def]
      exact ((continuous_apply i).sub (continuous_apply j)).norm
    exact isClosed_le continuous_const hcont_pd
  have hK_compact : IsCompact K_x :=
    (isCompact_closedBall (0 : Config N d) R_x).of_isClosed_subset
      hK_closed Set.inter_subset_left
  have hK_sub : K_x ⊆ collisionFreeSet N d := fun x hx ↦ by
    rw [mem_collisionFreeSet_iff]
    intro i j hij
    rw [← pairDist_pos_iff]
    exact hr_min_pos.trans_le (hx.2 i j hij)
  refine ⟨K_x, hK_compact, hK_sub, fun t ht ↦ ⟨?_, fun i j hij ↦
    hz.collisionLowerBound_le_pairDist hm hc ha hσ_min hσ_symm hσ_ge ht hij⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hRx t ht

/-- **Convergence to Equilibrium of Bounded Trajectories**:
Consider the damped multi-agent Lennard-Jones system with $N \ge 2$ agents in $\mathbb{R}^d$,
strictly positive masses $m_i > 0$, strictly positive damping coefficients $c_i > 0$, potential
depth $a > 0$, and symmetric interaction scales $\sigma_{ij} = \sigma_{ji} \ge \sigma_{\min} > 0$
($i \ne j$). For any global trajectory $\mathbf{z}(t) = (\mathbf{x}(t), \mathbf{v}(t))$ starting
from a collision-free initial state $\mathbf{z}_0 \in \Omega_{\mathrm{cf}}$ whose positions are
bounded on $[0, \infty)$ ($\exists R_x,\; \forall t \ge 0,\; \|\mathbf{x}(t)\| \le R_x$), there
exists a single collision-free equilibrium configuration
$\mathbf{x}_e \in (\mathbb{R}^d)^N \setminus \mathcal{C}$ such that:
1. $(\mathbf{x}_e, 0) \in \Omega_e$ (`equilibriumSet a σ`, i.e., $\mathbf{x}_e \notin \mathcal{C}$
   and $\nabla U(\mathbf{x}_e) = 0$),
2. $\lim_{t \to \infty} \mathbf{x}(t) = \mathbf{x}_e$ and
   $\lim_{t \to \infty} \mathbf{v}(t) = 0$ (hence $\lim_{t \to \infty} \mathbf{z}(t) =
   (\mathbf{x}_e, 0)$),
3. $\lim_{t \to \infty} \mathrm{dist}(\mathbf{z}(t), \Omega_e) = 0$,
4. The positive limit set $L^+(\mathbf{z}) = \mathrm{ODE.omegaLimitSet}\, \mathbf{z}$ equals
   $\{(\mathbf{x}_e, 0)\} \subseteq \Omega_e$,
5. The total mechanical energy converges monotonically to the equilibrium potential energy:
   $\lim_{t \to \infty} E(\mathbf{z}(t)) = U(\mathbf{x}_e)$. -/
theorem theorem_Th1_convergence_to_equilibrium (hN : 2 ≤ N)
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    ∃ x_e : Config N d,
      (x_e, (0 : Config N d)) ∈ equilibriumSet a σ ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 x_e) ∧
      Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 (x_e, 0)) ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (equilibriumSet a σ)) atTop (𝓝 0) ∧
      ODE.omegaLimitSet z = {(x_e, 0)} ∧
      ODE.omegaLimitSet z ⊆ equilibriumSet a σ ∧
      Tendsto (fun t ↦ totalEnergy m a σ (z t)) atTop (𝓝 (totalPotential a σ x_e)) := by
  obtain ⟨K_x, hK_compact, hK_sub, hxK⟩ :=
    hz.exists_isCompact_subset_collisionFreeSet_of_bounded hN hm
      (fun i ↦ (hc i).le) ha hσ_min hσ_symm hσ_ge hRx
  obtain ⟨x_e, hx_e_K, hgrad_zero, hx_lim, hv_lim⟩ :=
    ODE.haraux_jendoubi_second_order_convergence hm hc
      (isOpen_collisionFreeSet N d) hK_compact hK_sub
      (fun y hy ↦ analyticAt_totalPotential a σ (mem_collisionFreeSet_iff.mp hy))
      (fun y hy ↦ hasFDerivAt_totalPotential a hσ_symm (mem_collisionFreeSet_iff.mp hy))
      hxK (fun t ht ↦ hz.hasDerivAt_fst ht) (fun t ht ↦ hz.hasDerivAt_snd ht)
  have hx_e_cf : IsCollisionFreeConfig x_e := mem_collisionFreeSet_iff.mp (hK_sub hx_e_K)
  have hze_eq : (x_e, (0 : Config N d)) ∈ equilibriumSet a σ := ⟨hx_e_cf, rfl, hgrad_zero⟩
  have hz_lim : Tendsto z atTop (𝓝 (x_e, 0)) := hx_lim.prodMk_nhds hv_lim
  have hdist_lim : Tendsto (fun t ↦ Metric.infDist (z t) (equilibriumSet a σ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun t ↦ Metric.infDist_le_dist_of_mem hze_eq) ?_
    simpa only [dist_self] using hz_lim.dist (tendsto_const_nhds (x := (x_e, (0 : Config N d))))
  have hω_eq : ODE.omegaLimitSet z = {(x_e, 0)} :=
    ODE.omegaLimitSet_eq_singleton_of_tendsto hz_lim
  have hω_sub : ODE.omegaLimitSet z ⊆ equilibriumSet a σ := by
    simpa only [hω_eq, Set.singleton_subset_iff] using hze_eq
  have hE_lim : Tendsto (fun t ↦ totalEnergy m a σ (z t)) atTop (𝓝 (totalPotential a σ x_e)) := by
    have hU_lim : Tendsto (fun t ↦ totalPotential a σ (z t).1) atTop
        (𝓝 (totalPotential a σ x_e)) :=
      ((analyticAt_totalPotential a σ hx_e_cf).continuousAt.tendsto).comp hx_lim
    have hK_lim : Tendsto (fun t ↦ kineticEnergy m (z t).2) atTop (𝓝 0) := by
      have hcont_K : ContinuousAt (kineticEnergy m : Config N d → ℝ) 0 := by
        rw [funext (kineticEnergy_def m)]
        refine continuousAt_const.mul (continuousAt_sum fun i _ ↦ ?_)
        exact continuousAt_const.mul ((((continuous_apply i).continuousAt).norm).pow 2)
      simpa only [Function.comp_def, kineticEnergy_zero] using hcont_K.tendsto.comp hv_lim
    simpa only [totalEnergy_def, zero_add] using hK_lim.add hU_lim
  exact ⟨x_e, hze_eq, hx_lim, hv_lim, hz_lim, hdist_lim, hω_eq, hω_sub, hE_lim⟩

/-- Position-space projection of the equilibrium set:
$\Omega_{e,x} = \{\mathbf{x} \in (\mathbb{R}^d)^N : \mathbf{x} \notin \mathcal{C},\;
\nabla U(\mathbf{x}) = 0\}$. -/
def equilibriumConfigSet (a : ℝ) (σ : Fin N → Fin N → ℝ) : Set (Config N d) :=
  {x | IsCollisionFreeConfig x ∧ potentialGrad a σ x = 0}

/-- Definitional equality for `equilibriumConfigSet`. -/
lemma equilibriumConfigSet_def (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    equilibriumConfigSet (d := d) a σ =
      {x : Config N d | IsCollisionFreeConfig x ∧ potentialGrad a σ x = 0} := rfl

/-- Membership characterization for `equilibriumConfigSet`. -/
@[simp, grind =]
lemma mem_equilibriumConfigSet_iff {a : ℝ} {σ : Fin N → Fin N → ℝ} {x : Config N d} :
    x ∈ equilibriumConfigSet a σ ↔ IsCollisionFreeConfig x ∧ potentialGrad a σ x = 0 :=
  Iff.rfl

/-- Equivalence between `equilibriumConfigSet` and the zero-velocity slice of
`equilibriumSet`. -/
lemma equilibriumConfigSet_eq_slice (a : ℝ) (σ : Fin N → Fin N → ℝ) :
    equilibriumConfigSet (d := d) a σ =
      {x : Config N d | (x, (0 : Config N d)) ∈ equilibriumSet a σ} := by
  ext x; simp

/-- Uniform spatial translation preserves `equilibriumConfigSet`. -/
@[grind =]
lemma mem_equilibriumConfigSet_translateConfig_iff (a : ℝ) (σ : Fin N → Fin N → ℝ)
    (c : AgentPos d) (x : Config N d) :
    translateConfig c x ∈ equilibriumConfigSet a σ ↔ x ∈ equilibriumConfigSet a σ := by
  simp [equilibriumConfigSet]

/-- Uniform translation orbit $\{\mathbf{x} + \mathbf{c}\mathbf{1}_N : \mathbf{c} \in
\mathbb{R}^d\}$ of a configuration $\mathbf{x} \in (\mathbb{R}^d)^N$. -/
def translationOrbit (x : Config N d) : Set (Config N d) :=
  {y | ∃ c : AgentPos d, y = translateConfig c x}

/-- Definitional equality for `translationOrbit`. -/
lemma translationOrbit_def (x : Config N d) :
    translationOrbit x = {y : Config N d | ∃ c : AgentPos d, y = translateConfig c x} := rfl

/-- Membership characterization for `translationOrbit`. -/
@[simp, grind =]
lemma mem_translationOrbit_iff {x y : Config N d} :
    y ∈ translationOrbit x ↔ ∃ c : AgentPos d, y = translateConfig c x := Iff.rfl

/-- Every configuration belongs to its own uniform translation orbit. -/
lemma mem_translationOrbit_self (x : Config N d) : x ∈ translationOrbit x :=
  ⟨0, (translateConfig_zero x).symm⟩

/-- Every configuration in the uniform translation orbit of an equilibrium configuration is also
an equilibrium configuration. -/
theorem translationOrbit_subset_equilibriumConfigSet {a : ℝ} {σ : Fin N → Fin N → ℝ}
    {x : Config N d} (hx : x ∈ equilibriumConfigSet a σ) :
    translationOrbit x ⊆ equilibriumConfigSet a σ := by
  rintro y ⟨c, rfl⟩
  exact (mem_equilibriumConfigSet_translateConfig_iff a σ c x).mpr hx

/-- Center of mass $\bar{\mathbf{x}} = \frac{1}{N}\sum_{i=1}^N \mathbf{x}_i$ of an $N$-agent
configuration. -/
def centerOfMass (x : Config N d) : AgentPos d :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, x i

/-- Definitional equality for `centerOfMass`. -/
lemma centerOfMass_def (x : Config N d) :
    centerOfMass x = ((N : ℝ)⁻¹) • ∑ i : Fin N, x i := rfl

/-- Translation-centered configuration $\mathbf{x} - \bar{\mathbf{x}}\mathbf{1}_N$, invariant
under uniform spatial translations for $N \ge 1$. -/
def centeredConfig (x : Config N d) : Config N d :=
  translateConfig (-centerOfMass x) x

/-- Definitional equality for `centeredConfig`. -/
lemma centeredConfig_def (x : Config N d) :
    centeredConfig x = translateConfig (-centerOfMass x) x := rfl

/-- Under a uniform translation $\mathbf{x} \mapsto \mathbf{x} + \mathbf{c}\mathbf{1}_N$
($N \ge 1$), the center of mass shifts by $\mathbf{c}$. -/
@[simp, grind =]
lemma centerOfMass_translateConfig (hN : 1 ≤ N) (c : AgentPos d) (x : Config N d) :
    centerOfMass (translateConfig c x) = centerOfMass x + c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [centerOfMass_def, centerOfMass_def]
  simp only [translateConfig_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ N c, smul_smul, inv_mul_cancel₀ hN0, one_smul]

/-- The centered configuration `centeredConfig x` is invariant under uniform spatial
translations for $N \ge 1$. -/
@[simp, grind =]
theorem centeredConfig_translateConfig (hN : 1 ≤ N) (c : AgentPos d) (x : Config N d) :
    centeredConfig (translateConfig c x) = centeredConfig x := by
  ext i
  simp only [centeredConfig_def, translateConfig_apply, centerOfMass_translateConfig hN]
  abel_nf

/-- **Counterexample to non-uniform shifts in `Config N d`**:
While uniform spatial translations `(translateConfig c x_e, 0)` by a single vector
`c : AgentPos d` preserve `equilibriumSet a σ`, an arbitrary non-uniform shift `(x_e + δ, 0)`
with `δ : Config N d` need not remain an equilibrium, even when `x_e + δ` is collision-free
(clarifying the dimension notation in `ACC2026_arxiv2.tex:321-326`). -/
theorem not_mem_equilibriumSet_arbitrary_shift :
    let σ : Fin 2 → Fin 2 → ℝ := sigmaPair (fun _ : Fin 2 ↦ (1 : ℝ))
    let x_e : Config 2 2 := fun i ↦
      if i = 0 then 0 else EuclideanSpace.single (0 : Fin 2) (ljEquilibriumDist 1)
    let δ : Config 2 2 := fun i ↦
      if i = 0 then 0 else EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    (x_e, (0 : Config 2 2)) ∈ equilibriumSet 1 σ ∧
      IsCollisionFreeConfig (x_e + δ) ∧
      (x_e + δ, (0 : Config 2 2)) ∉ equilibriumSet 1 σ := by
  intro σ x_e δ
  have hσ_val : ∀ i j : Fin 2, σ i j = 1 := fun _ _ ↦ by
    simp only [σ, sigmaPair_def]; norm_num
  have hr_pos : 0 < ljEquilibriumDist 1 := ljEquilibriumDist_pos zero_lt_one
  have hnorm0 : ‖EuclideanSpace.single (0 : Fin 2) (ljEquilibriumDist 1)‖ =
      ljEquilibriumDist 1 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hdist_eq : pairDist x_e 0 1 = ljEquilibriumDist 1 := by
    rw [pairDist_def, show x_e 0 = 0 from rfl,
      show x_e 1 = EuclideanSpace.single (0 : Fin 2) (ljEquilibriumDist 1) from rfl,
      zero_sub, norm_neg, hnorm0]
  have hx_cf : IsCollisionFreeConfig x_e := fun i j hij ↦ by
    rw [← pairDist_pos_iff]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change 0 < pairDist x_e 0 1; rw [hdist_eq]; exact hr_pos
    · change 0 < pairDist x_e 1 0; rw [pairDist_comm, hdist_eq]; exact hr_pos
    · exact (hij rfl).elim
  have hx_grad : potentialGrad 1 σ x_e = 0 := by
    have hderiv0 : ljPairDeriv 1 1 (ljEquilibriumDist 1) = 0 :=
      (ljPairDeriv_eq_zero_iff zero_lt_one zero_lt_one hr_pos).mpr rfl
    ext i : 1
    fin_cases i
    · change potentialGrad 1 σ x_e 0 = 0
      have herase : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by decide
      rw [potentialGrad_apply, herase, Finset.sum_singleton, hσ_val, hdist_eq, hderiv0,
        zero_smul]
    · change potentialGrad 1 σ x_e 1 = 0
      have herase : Finset.univ.erase (1 : Fin 2) = {(0 : Fin 2)} := by decide
      rw [potentialGrad_apply, herase, Finset.sum_singleton, hσ_val, pairDist_comm, hdist_eq,
        hderiv0, zero_smul]
  have hshift_pos : 0 < ljEquilibriumDist 1 + 1 := by linarith
  have hshift_val : (x_e + δ) 1 =
      EuclideanSpace.single (0 : Fin 2) (ljEquilibriumDist 1 + 1) := by
    have h1 : (x_e + δ) 1 = EuclideanSpace.single (0 : Fin 2) (ljEquilibriumDist 1) +
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl
    rw [h1]
    ext k
    simp only [PiLp.add_apply, PiLp.single_apply]
    split_ifs <;> ring
  have hnorm_shift : ‖(x_e + δ) 1‖ = ljEquilibriumDist 1 + 1 := by
    rw [hshift_val, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hshift_pos]
  have hdist_shift : pairDist (x_e + δ) 0 1 = ljEquilibriumDist 1 + 1 := by
    rw [pairDist_def, show (x_e + δ) 0 = 0 by simp [x_e, δ], zero_sub, norm_neg, hnorm_shift]
  have hshift_cf : IsCollisionFreeConfig (x_e + δ) := fun i j hij ↦ by
    rw [← pairDist_pos_iff]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change 0 < pairDist (x_e + δ) 0 1; rw [hdist_shift]; exact hshift_pos
    · change 0 < pairDist (x_e + δ) 1 0; rw [pairDist_comm, hdist_shift]; exact hshift_pos
    · exact (hij rfl).elim
  refine ⟨⟨hx_cf, rfl, hx_grad⟩, hshift_cf, fun ⟨_, _, hgrad_shift⟩ ↦ ?_⟩
  have h0 : potentialGrad 1 σ (x_e + δ) 0 = 0 := congr_fun hgrad_shift 0
  have herase : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by decide
  rw [potentialGrad_apply, herase, Finset.sum_singleton, hσ_val, hdist_shift] at h0
  have hnorm_eq : ‖ljPairDeriv 1 1 (ljEquilibriumDist 1 + 1) • unitDir (x_e + δ) 0 1‖ = 0 := by
    rw [h0, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, norm_unitDir (hshift_cf 0 1 (by decide)), mul_one,
    abs_eq_zero] at hnorm_eq
  linarith [(ljPairDeriv_eq_zero_iff zero_lt_one zero_lt_one hshift_pos).mp hnorm_eq]

/-- Any global trajectory with bounded positions (`∀ t ≥ 0, ‖(z t).1‖ ≤ R_x`) and $m_i > 0$,
$c_i \ge 0$, $a \ge 0$, $\sigma_{ij} = \sigma_{ji}$ has bounded image `z '' Set.Ici 0` in phase
space. -/
theorem IsLJGlobalTrajectory.isBounded_of_bounded
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    Bornology.IsBounded (z '' Set.Ici 0) := by
  let E₀ : ℝ := totalEnergy m a σ z₀
  have hS_pos : 0 < 1 + ∑ j : Fin N, (m j)⁻¹ := by
    have : 0 ≤ ∑ j : Fin N, (m j)⁻¹ := Finset.sum_nonneg fun j _ ↦ (inv_pos.mpr (hm j)).le
    linarith
  let B_v : ℝ :=
    Real.sqrt (2 * (|E₀| + a * (Nat.choose N 2 : ℝ) + 1) * (1 + ∑ j : Fin N, (m j)⁻¹))
  have hB_v_pos : 0 < B_v := Real.sqrt_pos.mpr (by positivity)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max R_x B_v, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  refine max_le ((hRx t ht).trans (le_max_left R_x B_v)) ?_
  refine (pi_norm_le_iff_of_nonneg (hB_v_pos.le.trans (le_max_right R_x B_v))).mpr fun i ↦ ?_
  exact (norm_vel_le_of_totalEnergy_le hm a ha σ (totalPotential_ge_neg_mul_choose ha σ)
    (hz.totalEnergy_le_initial (fun j ↦ (hm j).ne') hc hσ_symm ht) i).trans
    (le_max_right R_x B_v)

/-- Nonemptiness of the $\omega$-limit set $L^+(\mathbf{z})$ for any bounded global trajectory. -/
theorem IsLJGlobalTrajectory.nonempty_omegaLimitSet
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    (ODE.omegaLimitSet z).Nonempty :=
  ODE.nonempty_omegaLimitSet_of_isBounded (hz.isBounded_of_bounded hm hc ha hσ_symm hRx)

/-- Compactness of the $\omega$-limit set $L^+(\mathbf{z})$ for any bounded global trajectory. -/
theorem IsLJGlobalTrajectory.isCompact_omegaLimitSet
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    IsCompact (ODE.omegaLimitSet z) :=
  ODE.isCompact_omegaLimitSet_of_isBounded (hz.isBounded_of_bounded hm hc ha hσ_symm hRx)

/-- Connectedness of the $\omega$-limit set $L^+(\mathbf{z})$ for any bounded global trajectory. -/
theorem IsLJGlobalTrajectory.isConnected_omegaLimitSet
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    IsConnected (ODE.omegaLimitSet z) :=
  ODE.isConnected_omegaLimitSet_of_isBounded hz.continuousOn
    (hz.isBounded_of_bounded hm hc ha hσ_symm hRx)

/-- LaSalle invariance inclusion $L^+(\mathbf{z}) \subseteq \Omega_e$: every $\omega$-limit
point of a bounded trajectory with $c_i > 0$ is a collision-free equilibrium. -/
theorem IsLJGlobalTrajectory.omegaLimitSet_subset_equilibriumSet
    (hN : 2 ≤ N) {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    ODE.omegaLimitSet z ⊆ equilibriumSet a σ := by
  intro w hw
  obtain ⟨t, ht0, ht_lim, hz_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hw
  have hx_lim : Tendsto (fun k ↦ (z (t k)).1) atTop (𝓝 w.1) :=
    continuous_fst.continuousAt.tendsto.comp hz_lim
  have hv_sub : Tendsto (fun k ↦ (z (t k)).2) atTop (𝓝 w.2) :=
    continuous_snd.continuousAt.tendsto.comp hz_lim
  have hv_all : Tendsto (fun s ↦ (z s).2) atTop (𝓝 0) :=
    hz.tendsto_velocity_zero hN hm hc ha hσ_min hσ_symm hσ_ge
  have hw2 : w.2 = 0 := tendsto_nhds_unique hv_sub (hv_all.comp ht_lim)
  obtain ⟨K_x, hK_compact, hK_sub, hxK⟩ :=
    hz.exists_isCompact_subset_collisionFreeSet_of_bounded hN hm
      (fun i ↦ (hc i).le) ha hσ_min hσ_symm hσ_ge hRx
  have hw1_cf : IsCollisionFreeConfig w.1 := mem_collisionFreeSet_iff.mp (hK_sub
    (hK_compact.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ hxK (t k) (ht0 k))))
  have hu_lim : Tendsto (fun s ↦ ∑ i : Fin N, ‖(z s).2 i‖ ^ 2) atTop (𝓝 0) := by
    have hu_i : ∀ i : Fin N, Tendsto (fun s ↦ ‖(z s).2 i‖ ^ 2) atTop (𝓝 0) := fun i ↦ by
      simpa using (((continuous_apply i).continuousAt.tendsto.comp hv_all).norm).pow 2
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hu_i i
  have hcluster : ∀ δ > 0, ∀ T : ℝ, ∃ s ≥ T, dist (z s).1 w.1 < δ := fun δ hδ T ↦ by
    obtain ⟨k, hk1, hk2⟩ := ((ht_lim.eventually (eventually_ge_atTop (max T 0))).and
      (hx_lim.eventually (Metric.ball_mem_nhds w.1 hδ))).exists
    exact ⟨t k, (le_max_left T 0).trans hk1, hk2⟩
  have hE_anti : AntitoneOn
      (fun s ↦ (1 / 2) * ∑ i : Fin N, m i * ‖(z s).2 i‖ ^ 2 + totalPotential a σ (z s).1)
      (Set.Ici 0) := by
    simpa only [totalEnergy_def, kineticEnergy_def] using
      hz.antitoneOn_totalEnergy (fun i ↦ (hm i).ne') (fun i ↦ (hc i).le) hσ_symm
  have hgrad0 := (ODE.gradU_eq_zero_and_tendsto_energy_of_cluster_point hm hc
    (analyticAt_totalPotential a σ hw1_cf).continuousAt
    (fun i ↦ (analyticAt_potentialGrad_apply a σ hw1_cf i).continuousAt)
    (fun s hs ↦ hz.hasDerivAt_fst hs) (fun s hs ↦ hz.hasDerivAt_snd hs)
    hE_anti hu_lim hv_all hcluster).1
  exact ⟨hw1_cf, hw2, hgrad0⟩

/-- Sequential characterization of $L^+(\mathbf{z})$ (Equation (29)):
$L^+(\mathbf{z}) = \{(\mathbf{y}, 0) : \exists t_n \to \infty \text{ s.t. }
\mathbf{x}(t_n) \to \mathbf{y}\}$. -/
theorem IsLJGlobalTrajectory.mem_omegaLimitSet_iff_eq29
    (hN : 2 ≤ N) {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) (w : PhaseState N d) :
    w ∈ ODE.omegaLimitSet z ↔
      w.2 = 0 ∧ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ (z (t k)).1) atTop (𝓝 w.1) := by
  refine ⟨fun hw ↦ ?_, fun ⟨hw2, t, ht, hx_lim⟩ ↦ ?_⟩
  · have hw2 : w.2 = 0 :=
      (hz.omegaLimitSet_subset_equilibriumSet hN hm hc ha hσ_min hσ_symm hσ_ge hRx hw).2.1
    obtain ⟨t, ht, hz_lim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.mp hw
    exact ⟨hw2, t, ht, continuous_fst.continuousAt.tendsto.comp hz_lim⟩
  · have hv_all := hz.tendsto_velocity_zero hN hm hc ha hσ_min hσ_symm hσ_ge
    have hz_lim : Tendsto (z ∘ t) atTop (𝓝 w) :=
      hx_lim.prodMk_nhds (hw2 ▸ (hv_all.comp ht))
    exact ODE.mem_omegaLimitSet_iff_exists_seq.mpr ⟨t, ht, hz_lim⟩

/-- Positive invariance of $L^+(\mathbf{z})$: every trajectory starting in $L^+(\mathbf{z})$
remains in $L^+(\mathbf{z})$ for all $t \ge 0$. -/
theorem IsLJGlobalTrajectory.omegaLimitSet_positivelyInvariant
    (hN : 2 ≤ N) {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x)
    {w₀ : PhaseState N d} (hw₀ : w₀ ∈ ODE.omegaLimitSet z)
    {w : ℝ → PhaseState N d} (hw : IsLJGlobalTrajectory m c a σ w₀ w)
    {t : ℝ} (ht : 0 ≤ t) :
    w t ∈ ODE.omegaLimitSet z := by
  have hw₀_eq : w₀ ∈ equilibriumSet a σ :=
    hz.omegaLimitSet_subset_equilibriumSet hN hm hc ha hσ_min hσ_symm hσ_ge hRx hw₀
  have hconst : IsLJGlobalTrajectory m c a σ w₀ (fun _ ↦ w₀) :=
    ⟨rfl, fun _ _ ↦ hw₀_eq.1, fun s _ ↦ by
      rw [ljStateVectorField_eq_zero_of_mem_equilibriumSet m c hw₀_eq]
      exact hasDerivAt_const s w₀⟩
  rw [hw.eqOn_Ici_of_eq_zero hconst ht]
  exact hw₀

/-- LaSalle position-space distance convergence (Equation (30)):
$\lim_{t \to \infty} \mathrm{dist}(\mathbf{x}(t), \Omega_{e,x}) = 0$, where
$\Omega_{e,x} = \{\mathbf{y} : (\mathbf{y}, 0) \in \Omega_e\}$. -/
theorem IsLJGlobalTrajectory.tendsto_infDist_positions_equilibriumSet
    (hN : 2 ≤ N) {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    Tendsto (fun t ↦
      Metric.infDist (z t).1 {y : Config N d | (y, (0 : Config N d)) ∈ equilibriumSet a σ})
      atTop (𝓝 0) := by
  have hne := hz.nonempty_omegaLimitSet hm (fun i ↦ (hc i).le) ha.le hσ_symm hRx
  have hsub := hz.omegaLimitSet_subset_equilibriumSet hN hm hc ha hσ_min hσ_symm hσ_ge hRx
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ ?_)
    (ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded
      (hz.isBounded_of_bounded hm (fun i ↦ (hc i).le) ha.le hσ_symm hRx))
  refine (Metric.le_infDist hne).mpr fun w hw ↦ ?_
  have hw_eq := hsub hw
  have hw1 : (w.1, (0 : Config N d)) ∈ equilibriumSet a σ := ⟨hw_eq.1, rfl, hw_eq.2.2⟩
  exact (Metric.infDist_le_dist_of_mem (x := (z t).1) hw1).trans
    (by rw [Prod.dist_eq]; exact le_max_left _ _)

/-- **LaSalle Invariance Properties of $L^+(\mathbf{z})$**:
For any bounded trajectory with $c_i > 0$, $L^+(\mathbf{z})$ is nonempty, compact, connected,
positively invariant, contained in $\Omega_e$, characterized by Equation (29), and attracts
both $\mathbf{z}(t)$ to $\Omega_e$ and $\mathbf{x}(t)$ to $\Omega_{e,x}$ in distance. -/
theorem IsLJGlobalTrajectory.omegaLimitSet_properties
    (hN : 2 ≤ N) {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    (ODE.omegaLimitSet z).Nonempty ∧
      IsCompact (ODE.omegaLimitSet z) ∧
      IsConnected (ODE.omegaLimitSet z) ∧
      ODE.omegaLimitSet z ⊆ equilibriumSet a σ ∧
      (∀ w₀ ∈ ODE.omegaLimitSet z, ∀ w : ℝ → PhaseState N d,
        IsLJGlobalTrajectory m c a σ w₀ w → ∀ t ≥ 0, w t ∈ ODE.omegaLimitSet z) ∧
      (∀ w : PhaseState N d, w ∈ ODE.omegaLimitSet z ↔
        w.2 = 0 ∧ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
          Tendsto (fun k ↦ (z (t k)).1) atTop (𝓝 w.1)) ∧
      Tendsto (fun t ↦ Metric.infDist (z t).1
        {y : Config N d | (y, (0 : Config N d)) ∈ equilibriumSet a σ}) atTop (𝓝 0) :=
  ⟨hz.nonempty_omegaLimitSet hm (fun i ↦ (hc i).le) ha.le hσ_symm hRx,
    hz.isCompact_omegaLimitSet hm (fun i ↦ (hc i).le) ha.le hσ_symm hRx,
    hz.isConnected_omegaLimitSet hm (fun i ↦ (hc i).le) ha.le hσ_symm hRx,
    hz.omegaLimitSet_subset_equilibriumSet hN hm hc ha hσ_min hσ_symm hσ_ge hRx,
    fun _ hw₀ _ hw _ ht ↦
      hz.omegaLimitSet_positivelyInvariant hN hm hc ha hσ_min hσ_symm hσ_ge hRx hw₀ hw ht,
    hz.mem_omegaLimitSet_iff_eq29 hN hm hc ha hσ_min hσ_symm hσ_ge hRx,
    hz.tendsto_infDist_positions_equilibriumSet hN hm hc ha hσ_min hσ_symm hσ_ge hRx⟩

/-- **Theorem III.1 with Intrinsic Positive Contact Distances**:
Eliminates the external $\sigma_{\min}$ parameter from `theorem_Th1_convergence_to_equilibrium` by
taking $\sigma_{\min} = \min_{i < j} \sigma_{ij} > 0$. -/
theorem theorem_Th1_of_pos_contact (hN : 2 ≤ N)
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {a : ℝ} (ha : 0 < a) {σ : Fin N → Fin N → ℝ}
    (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_pos : ∀ i j, i ≠ j → 0 < σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    ∃ x_e : Config N d,
      (x_e, (0 : Config N d)) ∈ equilibriumSet a σ ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 x_e) ∧
      Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 (x_e, 0)) ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (equilibriumSet a σ)) atTop (𝓝 0) ∧
      ODE.omegaLimitSet z = {(x_e, 0)} ∧
      ODE.omegaLimitSet z ⊆ equilibriumSet a σ ∧
      Tendsto (fun t ↦ totalEnergy m a σ (z t)) atTop (𝓝 (totalPotential a σ x_e)) := by
  have hup : (upperPairs N).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_upperPairs.mpr (by simp)⟩
  let σ_min : ℝ := (upperPairs N).inf' hup (fun p ↦ σ p.1 p.2)
  have hσ_min_pos : 0 < σ_min :=
    (Finset.lt_inf'_iff hup).mpr fun p hp ↦ hσ_pos p.1 p.2 (ne_of_lt (mem_upperPairs.mp hp))
  have hσ_ge : ∀ i j : Fin N, i ≠ j → σ_min ≤ σ i j := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Finset.inf'_le (fun p : Fin N × Fin N ↦ σ p.1 p.2)
        (mem_upperPairs (p := (i, j)).mpr hlt)
    · rw [hσ_symm i j]
      exact Finset.inf'_le (fun p : Fin N × Fin N ↦ σ p.1 p.2)
        (mem_upperPairs (p := (j, i)).mpr hgt)
  exact theorem_Th1_convergence_to_equilibrium hN hm hc ha hσ_min_pos hσ_symm hσ_ge hz hRx

/-- **Theorem III.1 for Bubble-Radius Contact Distances**:
Specializes `theorem_Th1_of_pos_contact` to $\sigma_{ij} = (q_i + q_j)/2$ (`sigmaPair q`) for
strictly positive agent bubble radii $q_i > 0$. -/
theorem theorem_Th1_of_sigmaPair (hN : 2 ≤ N)
    {m c q : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i) (hq : ∀ i, 0 < q i)
    {a : ℝ} (ha : 0 < a) {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a (sigmaPair q) z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    ∃ x_e : Config N d,
      (x_e, (0 : Config N d)) ∈ equilibriumSet a (sigmaPair q) ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 x_e) ∧
      Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 (x_e, 0)) ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (equilibriumSet a (sigmaPair q))) atTop (𝓝 0) ∧
      ODE.omegaLimitSet z = {(x_e, 0)} ∧
      ODE.omegaLimitSet z ⊆ equilibriumSet a (sigmaPair q) ∧
      Tendsto (fun t ↦ totalEnergy m a (sigmaPair q) (z t)) atTop
        (𝓝 (totalPotential a (sigmaPair q) x_e)) :=
  theorem_Th1_of_pos_contact hN hm hc ha (sigmaPair_comm q)
    (fun i j _ ↦ sigmaPair_pos hq i j) hz hRx

/-- **Convergence to Equilibrium Modulo Translations** (`\label{Th1}`,
`ACC2026_arxiv2.tex:321-326`):
Along any bounded trajectory, there exists an equilibrium configuration
$(\mathbf{x}_e, 0) \in \Omega_e$ whose entire uniform translation orbit
$\{\mathbf{x}_e + \mathbf{c}\mathbf{1}_N : \mathbf{c} \in \mathbb{R}^d\} \times \{0\}$ lies in
$\Omega_e$, such that $\mathrm{dist}(\mathbf{x}(t), \mathrm{translationOrbit}\,\mathbf{x}_e) \to
0$, the translation-invariant centered shape `centeredConfig (z t).1` converges to
`centeredConfig x_e`, every translated trajectory `translateConfig c (z t).1` converges to
`translateConfig c x_e`, and all relative vectors $\mathbf{x}_i(t) - \mathbf{x}_j(t)$ and
pairwise distances $r_{ij}(t)$ converge to those of $\mathbf{x}_e$. -/
theorem theorem_Th1_convergence_modulo_translations (hN : 2 ≤ N)
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    {R_x : ℝ} (hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x) :
    ∃ x_e : Config N d,
      (x_e, (0 : Config N d)) ∈ equilibriumSet a σ ∧
      (∀ y ∈ translationOrbit x_e, (y, (0 : Config N d)) ∈ equilibriumSet a σ) ∧
      Tendsto (fun t ↦ Metric.infDist (z t).1 (translationOrbit x_e)) atTop (𝓝 0) ∧
      ((centeredConfig x_e, (0 : Config N d)) ∈ equilibriumSet a σ ∧
        Tendsto (fun t ↦ centeredConfig (z t).1) atTop (𝓝 (centeredConfig x_e))) ∧
      (∀ u : AgentPos d,
        Tendsto (fun t ↦ translateConfig u (z t).1) atTop (𝓝 (translateConfig u x_e))) ∧
      (∀ i j : Fin N, Tendsto (fun t ↦ (z t).1 i - (z t).1 j) atTop (𝓝 (x_e i - x_e j))) ∧
      (∀ i j : Fin N, Tendsto (fun t ↦ pairDist (z t).1 i j) atTop (𝓝 (pairDist x_e i j))) ∧
      Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) := by
  obtain ⟨x_e, hze_eq, hx_lim, hv_lim, _, _, _, _, _⟩ :=
    theorem_Th1_convergence_to_equilibrium hN hm hc ha hσ_min hσ_symm hσ_ge hz hRx
  refine ⟨x_e, hze_eq, ?_, ?_, ?_, ?_, ?_, ?_, hv_lim⟩
  · rintro y ⟨u, rfl⟩
    exact (mem_equilibriumSet_translateConfig_iff a σ u (x_e, 0)).mpr hze_eq
  · refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun t ↦ Metric.infDist_le_dist_of_mem (mem_translationOrbit_self x_e)) ?_
    simpa only [dist_self] using hx_lim.dist (tendsto_const_nhds (x := x_e))
  · refine ⟨(mem_equilibriumSet_translateConfig_iff a σ (-centerOfMass x_e) (x_e, 0)).mpr hze_eq,
    ?_⟩
    have hcm_cont : Continuous (centerOfMass : Config N d → AgentPos d) :=
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i).const_smul ((N : ℝ)⁻¹)
    have hcm_lim : Tendsto (fun t ↦ centerOfMass (z t).1) atTop (𝓝 (centerOfMass x_e)) :=
      (hcm_cont.tendsto x_e).comp hx_lim
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simpa only [centeredConfig_def, translateConfig_apply] using
      (tendsto_pi_nhds.mp hx_lim i).add hcm_lim.neg
  · intro u
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simpa only [translateConfig_apply] using
      (tendsto_pi_nhds.mp hx_lim i).add tendsto_const_nhds
  · intro i j
    exact (((continuous_apply i).tendsto x_e).comp hx_lim).sub
      (((continuous_apply j).tendsto x_e).comp hx_lim)
  · intro i j
    exact ((((continuous_apply i).tendsto x_e).comp hx_lim).sub
      (((continuous_apply j).tendsto x_e).comp hx_lim)).norm

/-- The zero-dissipation set $\Omega_1$ is not positively invariant for $N \ge 2$, $d \ge 1$,
$m_i > 0$, $a > 0$, and $\sigma > 0$. -/
theorem not_invariant_zeroDissipationSet (hN : 2 ≤ N) (hd : 1 ≤ d)
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∃ z₀ ∈ zeroDissipationSet N d, ∃ z : ℝ → PhaseState N d,
      IsLJGlobalTrajectory m c a (fun _ _ ↦ σ) z₀ z ∧ ∃ t > 0, z t ∉ zeroDissipationSet N d := by
  let e₀ : AgentPos d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let δ : ℝ := σ / (2 * (N : ℝ))
  have hδ : 0 < δ := div_pos hσ (by positivity)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x₀ : Config N d := fun i ↦ ((i : ℝ) * δ) • e₀
  have hdist : ∀ i j : Fin N, pairDist x₀ i j = |(i : ℝ) - (j : ℝ)| * δ := fun i j ↦ by
    rw [pairDist_def, show x₀ i - x₀ j = (((i : ℝ) - (j : ℝ)) * δ) • e₀ by
      simp [x₀, sub_smul, sub_mul], norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, he₀,
      mul_one]
  have hx₀ : IsCollisionFreeConfig x₀ := fun i j hij ↦ by
    rw [← pairDist_pos_iff, hdist]
    exact mul_pos (abs_sub_pos.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij))) hδ
  obtain ⟨_, z, hz, _, _, _, _⟩ := lemma_gwp_global_well_posedness hN hm hc ha hσ
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ le_rfl) (z₀ := (x₀, 0)) hx₀
  refine ⟨(x₀, 0), ⟨hx₀, rfl⟩, z, hz, ?_⟩
  by_contra hnot; push Not at hnot
  have hgrad := (mem_equilibriumSet_of_isLJGlobalTrajectory_mem_zeroDissipationSet hm hz fun t ht ↦
    ht.eq_or_lt.elim (fun h ↦ h ▸ hz.apply_zero ▸ ⟨hx₀, rfl⟩) (hnot t)).1.2.2
  let i₀ : Fin N := ⟨0, by omega⟩
  have hi₀ := congr_fun hgrad i₀
  have hterm : ∀ j ∈ Finset.univ.erase i₀,
      ljPairDeriv a σ (pairDist x₀ i₀ j) • unitDir x₀ i₀ j =
        ljPairDeriv a σ (pairDist x₀ i₀ j) • (-e₀) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero fun h ↦ (Finset.ne_of_mem_erase hj).symm (Fin.ext h.symm))
    have hr0 : pairDist x₀ i₀ j = (j : ℝ) * δ := by
      rw [hdist]; simp only [i₀, CharP.cast_eq_zero, zero_sub, abs_neg, abs_of_pos hj_pos]
    rw [unitDir_def, ← pairDist_def, hr0, show x₀ i₀ - x₀ j = -(((j : ℝ) * δ) • e₀) by
      simp [x₀, i₀], smul_neg, smul_smul, inv_mul_cancel₀ (mul_pos hj_pos hδ).ne', one_smul]
  rw [potentialGrad_apply, Finset.sum_congr rfl hterm, ← Finset.sum_smul, Pi.zero_apply,
    smul_eq_zero, neg_eq_zero] at hi₀
  have hneg : ∀ j ∈ Finset.univ.erase i₀, ljPairDeriv a σ (pairDist x₀ i₀ j) < 0 := fun j hj ↦ by
    have hr_lt : pairDist x₀ i₀ j < ljEquilibriumDist σ := by
      rw [hdist]; simp only [i₀, CharP.cast_eq_zero, zero_sub, abs_neg, Nat.abs_cast]
      calc (j : ℝ) * δ < (N : ℝ) * δ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr j.isLt) hδ
        _ = σ / 2 := by dsimp only [δ]; field_simp
        _ < ljEquilibriumDist σ := (half_lt_self hσ).trans (lt_ljEquilibriumDist hσ)
    have hf := (ljPairForce_pos_iff ha hσ
      (hx₀.pairDist_pos (Finset.ne_of_mem_erase hj).symm)).mpr hr_lt
    rwa [ljPairForce_def, neg_pos] at hf
  have hne : (Finset.univ.erase i₀).Nonempty := ⟨⟨1, by omega⟩, Finset.mem_erase.mpr
    ⟨fun h ↦ by simpa [i₀] using congrArg Fin.val h, Finset.mem_univ _⟩⟩
  exact (Finset.sum_neg hneg hne).ne
    (hi₀.resolve_right fun h ↦ by simpa [he₀] using congrArg norm h)

/-- **Theorem III.1 for Bornology-Bounded Position Trajectories**. -/
theorem theorem_Th1_of_isBounded (hN : 2 ≤ N)
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hbdd : Bornology.IsBounded ((fun t : ℝ ↦ (z t).1) '' Set.Ici 0)) :
    ∃ x_e : Config N d,
      (x_e, (0 : Config N d)) ∈ equilibriumSet a σ ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 x_e) ∧
      Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 (x_e, 0)) ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (equilibriumSet a σ)) atTop (𝓝 0) ∧
      ODE.omegaLimitSet z = {(x_e, 0)} ∧
      ODE.omegaLimitSet z ⊆ equilibriumSet a σ ∧
      Tendsto (fun t ↦ totalEnergy m a σ (z t)) atTop (𝓝 (totalPotential a σ x_e)) := by
  obtain ⟨R_x, hR_x⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  exact theorem_Th1_convergence_to_equilibrium hN hm hc ha hσ_min hσ_symm hσ_ge hz
    fun t ht ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hR_x ⟨t, ht, rfl⟩

/-- **Theorem III.1 for $N \le 1$ Agents**. -/
theorem theorem_Th1_trivial (hN : N ≤ 1)
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    (a : ℝ) (σ : Fin N → Fin N → ℝ)
    {z₀ : PhaseState N d} {z : ℝ → PhaseState N d}
    (hz : IsLJGlobalTrajectory m c a σ z₀ z) :
    ∃ x_e : Config N d,
      (x_e, (0 : Config N d)) ∈ equilibriumSet a σ ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 x_e) ∧
      Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 (x_e, 0)) ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (equilibriumSet a σ)) atTop (𝓝 0) ∧
      ODE.omegaLimitSet z = {(x_e, 0)} ∧
      ODE.omegaLimitSet z ⊆ equilibriumSet a σ ∧
      Tendsto (fun t ↦ totalEnergy m a σ (z t)) atTop (𝓝 (totalPotential a σ x_e)) := by
  have hcf : ∀ x : Config N d, IsCollisionFreeConfig x :=
    fun _ _ _ hij ↦ (hij (Fin.ext (by omega))).elim
  have hgrad : ∀ x : Config N d, potentialGrad a σ x = 0 := fun x ↦ by
    ext i : 1
    have he : Finset.univ.erase i = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j hj ↦ (Finset.ne_of_mem_erase hj) (Fin.ext (by omega))
    simp [potentialGrad_apply, he]
  suffices hconv : ∃ x_e : Config N d,
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 x_e) ∧ Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) by
    obtain ⟨x_e, hx, hv⟩ := hconv
    have hze : (x_e, (0 : Config N d)) ∈ equilibriumSet a σ := ⟨hcf x_e, rfl, hgrad x_e⟩
    have hz_lim : Tendsto z atTop (𝓝 (x_e, 0)) := hx.prodMk_nhds hv
    have hU : Tendsto (fun t ↦ totalPotential a σ (z t).1) atTop
        (𝓝 (totalPotential a σ x_e)) :=
      ((analyticAt_totalPotential a σ (hcf x_e)).continuousAt.tendsto).comp hx
    have hK : Tendsto (fun t ↦ kineticEnergy m (z t).2) atTop (𝓝 0) := by
      have hcK : ContinuousAt (kineticEnergy m : Config N d → ℝ) 0 := by
        rw [funext (kineticEnergy_def m)]
        exact continuousAt_const.mul (continuousAt_sum fun i _ ↦
          continuousAt_const.mul ((((continuous_apply i).continuousAt).norm).pow 2))
      simpa only [Function.comp_def, kineticEnergy_zero] using hcK.tendsto.comp hv
    exact ⟨x_e, hze, hx, hv, hz_lim,
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ Metric.infDist_le_dist_of_mem hze)
        (by simpa only [dist_self] using
          hz_lim.dist (tendsto_const_nhds (x := (x_e, (0 : Config N d))))),
      ODE.omegaLimitSet_eq_singleton_of_tendsto hz_lim,
      by simpa only [ODE.omegaLimitSet_eq_singleton_of_tendsto hz_lim,
        Set.singleton_subset_iff] using hze,
      by simpa only [totalEnergy_def, zero_add] using hK.add hU⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl
  · exact ⟨0,
      (show (fun t ↦ (z t).1) = fun _ ↦ (0 : Config 0 d) from
        funext fun t ↦ funext fun i ↦ Fin.elim0 i) ▸ tendsto_const_nhds,
      (show (fun t ↦ (z t).2) = fun _ ↦ (0 : Config 0 d) from
        funext fun t ↦ funext fun i ↦ Fin.elim0 i) ▸ tendsto_const_nhds⟩
  · let r : ℝ := c 0 / m 0
    have hr : 0 < r := div_pos (hc 0) (hm 0)
    let f₁ : ℝ → AgentPos d := fun t ↦ z₀.1 0 + ((m 0 / c 0) * (1 - Real.exp (-r * t))) • z₀.2 0
    let f₂ : ℝ → AgentPos d := fun t ↦ Real.exp (-r * t) • z₀.2 0
    let w : ℝ → PhaseState 1 d := fun t ↦ (fun _ ↦ f₁ t, fun _ ↦ f₂ t)
    have hw0 : w 0 = z₀ := Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; simp [w, f₁])
      (funext fun i ↦ by rw [Fin.eq_zero i]; simp [w, f₂])
    let L : AgentPos d →L[ℝ] Config 1 d :=
      ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ (AgentPos d)
    have hw_deriv : ∀ t : ℝ, HasDerivAt w (ljStateVectorField m c a σ (w t)) t := fun t ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (Real.exp (-r * t) * -r) t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-r)).exp
      have hf₁ : HasDerivAt f₁ (f₂ t) t := by
        have hc0 : HasDerivAt (fun s : ℝ ↦ (m 0 / c 0) * (1 - Real.exp (-r * s)))
            (Real.exp (-r * t)) t := by
          refine (((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul
            (m 0 / c 0)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
          dsimp only [r]; field_simp [(hc 0).ne', (hm 0).ne']; ring
        exact (hc0.smul_const (z₀.2 0)).const_add (z₀.1 0)
      have hf₂ : HasDerivAt f₂ ((m 0)⁻¹ • (-c 0 • f₂ t)) t := by
        have hsmul : (Real.exp (-r * t) * -r) • z₀.2 0 = (m 0)⁻¹ • (-c 0 • f₂ t) := by
          rw [neg_smul, smul_neg, smul_smul, smul_smul, ← neg_smul]
          congr 1; dsimp only [r]; ring
        exact hsmul ▸ hexp.smul_const (z₀.2 0)
      exact hasDerivAt_iff_hasFDerivAt.mpr
        (((L.hasFDerivAt.comp t (hasDerivAt_iff_hasFDerivAt.mp hf₁)).prodMk
          (L.hasFDerivAt.comp t (hasDerivAt_iff_hasFDerivAt.mp hf₂))).congr_fderiv
            (ContinuousLinearMap.ext fun s ↦ Prod.ext (by ext i; simp [w, L])
              (by ext i; rw [Fin.eq_zero i]; simp [w, L, ljStateVectorField_snd])))
    have heq : Set.EqOn w z (Set.Ici 0) :=
      IsLJGlobalTrajectory.eqOn_Ici_of_eq_zero ⟨hw0, fun t _ ↦ hcf (w t).1, fun t _ ↦ hw_deriv t⟩ hz
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_const_mul_atBot_of_neg (neg_neg_iff_pos.mpr hr)).mpr tendsto_id)
    refine ⟨fun _ ↦ z₀.1 0 + (m 0 / c 0) • z₀.2 0,
      (tendsto_pi_nhds.mpr fun _ ↦ ?_).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ congrArg Prod.fst (heq ht)),
      (tendsto_pi_nhds.mpr fun _ ↦ ?_).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ congrArg Prod.snd (heq ht))⟩
    · have hc_lim : Tendsto (fun t ↦ (m 0 / c 0) * (1 - Real.exp (-r * t)))
          atTop (𝓝 (m 0 / c 0)) := by
        simpa only [sub_zero, mul_one] using
          (tendsto_const_nhds (x := (1 : ℝ)).sub hexp_lim).const_mul (m 0 / c 0)
      exact (hc_lim.smul (tendsto_const_nhds (x := z₀.2 0))).const_add (z₀.1 0)
    · simpa only [w, f₂, Pi.zero_apply, zero_smul] using
        hexp_lim.smul (tendsto_const_nhds (x := z₀.2 0))

end LaSalleAndTheorem1
end Papers.arxiv_2605_01161
end
