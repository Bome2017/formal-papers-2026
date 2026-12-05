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
public import Papers.arxiv_2605_01161.Trajectories

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Minimum Inter-Agent Distance and Global Well-Posedness

Formalizes the minimum inter-agent distance $r_{\min}(\mathbf{x}) = \min_{i < j} r_{ij}$ and the
global well-posedness and uniform collision-avoidance analysis of Section II of Hemanta Ban, Seddik
M. Djouadi, and Kevin Tomsovic, *"Distributed Attraction-Repulsion Potential for Multi-Agent
Formation Control"* (`arXiv:2605.01161v1`), under standard Lean axioms, building on
`PaperLib.Analysis.ODE.{AutonomousFlow, DissipativeGradientDecay}` and
`Papers.arxiv_2605_01161.Trajectories`.

## Main declarations

- `minPairDist`, `minPairDist_def`, `le_minPairDist_iff`, `minPairDist_le`,
  `IsLJGlobalTrajectory.collisionLowerBound_le_minPairDist`: minimum inter-agent distance
  $r_{\min}(\mathbf{x}) = \min_{i < j} r_{ij}$ and its uniform positive lower bound along global
  trajectories.
- `lemma_gwp_global_well_posedness`, `lemma_gwp_of_pos_contact`, `lemma_gwp_of_sigmaPair`,
  `lemma_gwp_global_well_posedness_trivial`: global forward existence, uniqueness, energy
  non-increase, and uniform collision exclusion.

## Source correspondence

From `ACC2026_arxiv2.tex`: `\label{eq23}` (lines 416–420) and
`\label{lem:gwp}` (lines 422–434).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_01161

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Topology

/-! ### Minimum Inter-Agent Distance and Global Well-Posedness -/

section GlobalWellPosedness

variable {N d : ℕ}

/-- Minimum inter-agent distance $r_{\min}(\mathbf{x}) = \min_{i < j} \|\mathbf{x}_i -
\mathbf{x}_j\|$ for $N \ge 2$ agents. -/
def minPairDist (hN : 2 ≤ N) (x : Config N d) : ℝ :=
  (upperPairs N).inf' (nonempty_upperPairs hN) (fun p ↦ pairDist x p.1 p.2)

/-- Definitional equality for `minPairDist`. -/
lemma minPairDist_def (hN : 2 ≤ N) (x : Config N d) :
    minPairDist hN x =
      (upperPairs N).inf' (nonempty_upperPairs hN) (fun p ↦ pairDist x p.1 p.2) := rfl

/-- Characterization of lower bounds on the minimum inter-agent distance:
$r \le r_{\min}(\mathbf{x})$ if and only if $r \le r_{ij}$ for all distinct agents $i \ne j$. -/
theorem le_minPairDist_iff {hN : 2 ≤ N} {x : Config N d} {r : ℝ} :
    r ≤ minPairDist hN x ↔ ∀ i j : Fin N, i ≠ j → r ≤ pairDist x i j := by
  refine ⟨fun hr i j hij ↦ hr.trans ?_, fun h ↦ ?_⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Finset.inf'_le (fun p : Fin N × Fin N ↦ pairDist x p.1 p.2)
        (mem_upperPairs (p := (i, j)).mpr hlt)
    · rw [pairDist_comm x i j]
      exact Finset.inf'_le (fun p : Fin N × Fin N ↦ pairDist x p.1 p.2)
        (mem_upperPairs (p := (j, i)).mpr hgt)
  · rw [minPairDist_def, Finset.le_inf'_iff]
    intro p hp
    exact h p.1 p.2 (ne_of_lt (mem_upperPairs.mp hp))

/-- For any $N \ge 2$ and distinct agents $i \ne j$, $r_{\min}(\mathbf{x}) \le r_{ij}$. -/
theorem minPairDist_le (hN : 2 ≤ N) (x : Config N d) {i j : Fin N} (hij : i ≠ j) :
    minPairDist hN x ≤ pairDist x i j :=
  le_minPairDist_iff.mp le_rfl i j hij

/-- Uniform lower bound on the minimum inter-agent distance
$r_{\min}(t) \ge \left(\frac{2a\sigma_{\min}^{12}}{E_0 + 2a\binom{N}{2}}\right)^{1/12} > 0$
along any global trajectory. -/
theorem IsLJGlobalTrajectory.collisionLowerBound_le_minPairDist (hN : 2 ≤ N)
    {m c : Fin N → ℝ} {a σ_min : ℝ} {σ : Fin N → Fin N → ℝ} {z₀ : PhaseState N d}
    {z : ℝ → PhaseState N d} (hz : IsLJGlobalTrajectory m c a σ z₀ z)
    (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i) (ha : 0 < a) (hσ_min : 0 < σ_min)
    (hσ_symm : ∀ i j, σ i j = σ j i) (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {t : ℝ} (ht : 0 ≤ t) :
    collisionLowerBound N a σ_min (totalEnergy m a σ z₀) ≤ minPairDist hN (z t).1 :=
  le_minPairDist_iff.mpr fun _ _ hij ↦
    hz.collisionLowerBound_le_pairDist hm hc ha hσ_min hσ_symm hσ_ge ht hij

private lemma existsUnique_global_ljTrajectory
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    (a : ℝ) {a_lb : ℝ} (ha_lb : 0 ≤ a_lb)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hU_lb : ∀ x : Config N d, -a_lb * (Nat.choose N 2 : ℝ) ≤ totalPotential a σ x)
    {F : Set (Config N d)} (hF_closed : IsClosed F) (hF_sub : F ⊆ collisionFreeSet N d)
    {z₀ : PhaseState N d} (hz₀ : IsCollisionFreeConfig z₀.1)
    (hF_traj : ∀ {T_max : ℝ} {z : ℝ → PhaseState N d},
      0 < T_max → z 0 = z₀ →
      (∀ t ∈ Set.Ico 0 T_max, IsCollisionFreeConfig (z t).1 ∧
        HasDerivAt z (ljStateVectorField m c a σ (z t)) t) →
      (∀ t ∈ Set.Ico 0 T_max, totalEnergy m a σ (z t) ≤ totalEnergy m a σ z₀) →
      ∀ t ∈ Set.Ico 0 T_max, (z t).1 ∈ F) :
    ∃ z : ℝ → PhaseState N d,
      IsLJGlobalTrajectory m c a σ z₀ z ∧
      ContinuousOn (fun t ↦ ljStateVectorField m c a σ (z t)) (Set.Ici 0) ∧
      AntitoneOn (fun t ↦ totalEnergy m a σ (z t)) (Set.Ici 0) ∧
      (∀ w : ℝ → PhaseState N d, w 0 = z₀ →
        (∀ t ≥ 0, IsCollisionFreeConfig (w t).1 ∧
          HasDerivWithinAt w (ljStateVectorField m c a σ (w t)) (Set.Ici 0) t) →
        Set.EqOn w z (Set.Ici 0)) := by
  let E₀ : ℝ := totalEnergy m a σ z₀
  have hU_open : IsOpen (collisionFreePhaseSet N d) := isOpen_collisionFreePhaseSet N d
  have hv_cd1 : ContDiffOn ℝ 1 (ljStateVectorField m c a σ) (collisionFreePhaseSet N d) :=
    (contDiffOn_ljStateVectorField m c a σ).of_le le_top
  obtain ⟨J, z, hJ_open, hJ_ord, h0J, hz0, hz_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open hU_open hv_cd1 hz₀
  let B_v : ℝ :=
    Real.sqrt (2 * (|E₀| + a_lb * (Nat.choose N 2 : ℝ) + 1) * (1 + ∑ j : Fin N, (m j)⁻¹))
  have hS_pos : 0 < 1 + ∑ j : Fin N, (m j)⁻¹ := by
    have : 0 ≤ ∑ j : Fin N, (m j)⁻¹ := Finset.sum_nonneg fun j _ ↦ (inv_pos.mpr (hm j)).le
    linarith
  have hB_v_pos : 0 < B_v := Real.sqrt_pos.mpr (by positivity)
  have hIci_sub : Set.Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      let T_max : ℝ := sSup J
      have hT_pos : 0 < T_max :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Set.Ico 0 T_max ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hdx_t : ∀ t ∈ Set.Ico 0 T_max, ∀ i, HasDerivAt (fun s ↦ (z s).1 i) ((z t).2 i) t :=
        fun t ht i ↦ hasDerivAt_iff_hasFDerivAt.mpr <|
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i).comp
            (ContinuousLinearMap.fst ℝ (Config N d) (Config N d))).hasFDerivAt).comp t
            (hz_sol t (hIco_sub ht)).2.hasFDerivAt
      have hdv_t : ∀ t ∈ Set.Ico 0 T_max, ∀ i,
          HasDerivAt (fun s ↦ (z s).2 i)
            ((m i)⁻¹ • (-c i • (z t).2 i - potentialGrad a σ (z t).1 i)) t := fun t ht i ↦
        hasDerivAt_iff_hasFDerivAt.mpr <|
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ AgentPos d) i).comp
            (ContinuousLinearMap.snd ℝ (Config N d) (Config N d))).hasFDerivAt).comp t
            (hz_sol t (hIco_sub ht)).2.hasFDerivAt
      have hE_d : ∀ t ∈ Set.Ico 0 T_max,
          HasDerivAt (fun s ↦ totalEnergy m a σ (z s))
            (-∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2) t := fun t ht ↦
        hasDerivAt_totalEnergy (fun i ↦ (hm i).ne') a hσ_symm
          (hz_sol t (hIco_sub ht)).1 (hdx_t t ht) (hdv_t t ht)
      have hE_anti_Ico : AntitoneOn (fun s ↦ totalEnergy m a σ (z s)) (Set.Ico 0 T_max) :=
        antitoneOn_of_deriv_nonpos (convex_Ico 0 T_max)
          (fun t ht ↦ (hE_d t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hE_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [(hE_d t (interior_subset ht)).deriv]
            have : 0 ≤ ∑ i : Fin N, c i * ‖(z t).2 i‖ ^ 2 :=
              Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
            linarith)
      have hE_le : ∀ t ∈ Set.Ico 0 T_max, totalEnergy m a σ (z t) ≤ E₀ := fun t ht ↦ by
        simpa only [E₀, hz0] using hE_anti_Ico ⟨le_rfl, hT_pos⟩ ht ht.1
      have hz_F : ∀ t ∈ Set.Ico 0 T_max, (z t).1 ∈ F :=
        hF_traj hT_pos hz0 (fun t ht ↦ hz_sol t (hIco_sub ht)) hE_le
      have hv_bd : ∀ t ∈ Set.Ico 0 T_max, ∀ i : Fin N, ‖(z t).2 i‖ ≤ B_v := fun t ht i ↦
        norm_vel_le_of_totalEnergy_le hm a ha_lb σ hU_lb (hE_le t ht) i
      have hx_bd : ∀ t ∈ Set.Ico 0 T_max, ∀ i : Fin N,
          ‖(z t).1 i‖ ≤ ‖z₀.1‖ + T_max * B_v := fun t ht i ↦ by
        have hdiff := ODE.norm_sub_le_integral_of_hasDerivAt (w := fun _ ↦ B_v) ht.1
          continuousOn_const (fun s hs ↦ hdx_t s ⟨hs.1, hs.2.trans_lt ht.2⟩ i)
          (fun s hs ↦ hv_bd s ⟨hs.1, hs.2.trans_lt ht.2⟩ i)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hz0] at hdiff
        have h1 : ‖(z t).1 i‖ ≤ ‖z₀.1 i‖ + ‖(z t).1 i - z₀.1 i‖ := by
          simpa using norm_add_le (z₀.1 i) ((z t).1 i - z₀.1 i)
        have h2 : ‖z₀.1 i‖ ≤ ‖z₀.1‖ := norm_le_pi_norm z₀.1 i
        have h3 : t * B_v ≤ T_max * B_v := mul_le_mul_of_nonneg_right ht.2.le hB_v_pos.le
        linarith
      let R_max : ℝ := ‖z₀.1‖ + T_max * B_v + B_v + 1
      let K : Set (PhaseState N d) :=
        Metric.closedBall 0 R_max ∩ {w : PhaseState N d | w.1 ∈ F}
      have hK_compact : IsCompact K :=
        (isCompact_closedBall (0 : PhaseState N d) R_max).of_isClosed_subset
          (isClosed_closedBall.inter (hF_closed.preimage continuous_fst)) Set.inter_subset_left
      have hK_sub : K ⊆ collisionFreePhaseSet N d := fun w hw ↦
        mem_collisionFreeSet_iff.mp (hF_sub hw.2)
      have hz_in_K : ∀ t ∈ Set.Ico 0 T_max, z t ∈ K := fun t ht ↦ by
        refine ⟨?_, hz_F t ht⟩
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        have h1 : ‖(z t).1‖ ≤ ‖z₀.1‖ + T_max * B_v :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hx_bd t ht)
        have h2 : ‖(z t).2‖ ≤ B_v :=
          (pi_norm_le_iff_of_nonneg hB_v_pos.le).mpr (hv_bd t ht)
        have h3 : 0 ≤ T_max * B_v := mul_nonneg hT_pos.le hB_v_pos.le
        exact max_le (by linarith) (by linarith [norm_nonneg z₀.1])
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos) (hescape hbdd K hK_compact hK_sub)).exists
      exact ht_notK (hz_in_K t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  have hz_traj : IsLJGlobalTrajectory m c a σ z₀ z :=
    ⟨hz0, fun t ht ↦ (hz_sol t (hIci_sub ht)).1, fun t ht ↦ (hz_sol t (hIci_sub ht)).2⟩
  refine ⟨z, hz_traj, ?_, hz_traj.antitoneOn_totalEnergy (fun i ↦ (hm i).ne') hc hσ_symm,
    fun w hw0 hw_sol ↦
      ODE.eqOn_Ici_of_contDiffOn_open hU_open hv_cd1
        (fun t ht ↦ ⟨(hw_sol t ht).1, (hw_sol t ht).2⟩)
        (fun t ht ↦ ⟨hz_traj.mem_collisionFreePhaseSet ht, hz_traj.hasDerivWithinAt_Ici ht⟩)
        (hw0.trans hz_traj.apply_zero.symm)⟩
  exact (contDiffOn_ljStateVectorField m c a σ).continuousOn.comp hz_traj.continuousOn
    fun t ht ↦ hz_traj.mem_collisionFreePhaseSet ht

/-- **Global Well-Posedness and Collision Avoidance**:
For $N \ge 2$ agents in $\mathbb{R}^d$ with masses $m_i > 0$, damping coefficients $c_i \ge 0$,
potential depth $a > 0$, and symmetric interaction scales $\sigma_{ij} = \sigma_{ji} \ge
\sigma_{\min} > 0$ ($i \ne j$), and for any collision-free initial state
$\mathbf{z}_0 = (\mathbf{x}(0), \mathbf{v}(0)) \in ((\mathbb{R}^d)^N \setminus \mathcal{C}) \times
(\mathbb{R}^d)^N$:
1. There exists a unique global forward trajectory $\mathbf{z} \in C^1([0, \infty))$ solving the
   damped multi-agent Lennard-Jones system (`IsLJGlobalTrajectory m c a σ z₀ z`), unique among all
   collision-free forward `HasDerivWithinAt` solutions on $[0, \infty)$,
2. The total mechanical energy $E(\mathbf{z}(t))$ is non-increasing on $[0, \infty)$
   ($E(\mathbf{z}(t)) \le E(\mathbf{z}_0)$),
3. The trajectory remains strictly collision-free for all $t \ge 0$, with every pairwise distance
   uniformly bounded below by
   $$r_{ij}(t) \ge r_{\min} = \left(\frac{2a\sigma_{\min}^{12}}{E(\mathbf{z}_0) +
   2a\binom{N}{2}}\right)^{1/12} > 0 \qquad (\forall t \ge 0,\; \forall i \ne j).$$ -/
theorem lemma_gwp_global_well_posedness (hN : 2 ≤ N)
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    {a σ_min : ℝ} (ha : 0 < a) (hσ_min : 0 < σ_min)
    {σ : Fin N → Fin N → ℝ} (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_ge : ∀ i j, i ≠ j → σ_min ≤ σ i j)
    {z₀ : PhaseState N d} (hz₀ : IsCollisionFreeConfig z₀.1) :
    0 < collisionLowerBound N a σ_min (totalEnergy m a σ z₀) ∧
    ∃ z : ℝ → PhaseState N d,
      IsLJGlobalTrajectory m c a σ z₀ z ∧
      ContinuousOn (fun t ↦ ljStateVectorField m c a σ (z t)) (Set.Ici 0) ∧
      AntitoneOn (fun t ↦ totalEnergy m a σ (z t)) (Set.Ici 0) ∧
      (∀ t ≥ 0, ∀ i j : Fin N, i ≠ j →
        collisionLowerBound N a σ_min (totalEnergy m a σ z₀) ≤ pairDist (z t).1 i j) ∧
      (∀ w : ℝ → PhaseState N d, w 0 = z₀ →
        (∀ t ≥ 0, IsCollisionFreeConfig (w t).1 ∧
          HasDerivWithinAt w (ljStateVectorField m c a σ (w t)) (Set.Ici 0) t) →
        Set.EqOn w z (Set.Ici 0)) := by
  let r_min : ℝ := collisionLowerBound N a σ_min (totalEnergy m a σ z₀)
  have hr_min_pos : 0 < r_min :=
    collisionLowerBound_pos hN (fun i ↦ (hm i).le) ha hσ_min σ le_rfl
  let F : Set (Config N d) := {x : Config N d | ∀ i j : Fin N, i ≠ j → r_min ≤ pairDist x i j}
  have hF_closed : IsClosed F := by
    have h_eq : F = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j),
        {x : Config N d | r_min ≤ pairDist x i j} := by ext x; simp [F]
    rw [h_eq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (((continuous_apply i).sub (continuous_apply j)).norm)
  have hF_sub : F ⊆ collisionFreeSet N d := fun x hx ↦
    mem_collisionFreeSet_iff.mpr fun i j hij ↦
      pairDist_pos_iff.mp (hr_min_pos.trans_le (hx i j hij))
  obtain ⟨z, hz_traj, hcont, hanti, huniq⟩ :=
    existsUnique_global_ljTrajectory hm hc a ha.le hσ_symm
      (totalPotential_ge_neg_mul_choose ha.le σ) hF_closed hF_sub hz₀
      fun _ _ hsol hE t ht i j hij ↦
        collisionLowerBound_le_pairDist (fun k ↦ (hm k).le) ha hσ_min hσ_ge
          (hsol t ht).1 (hE t ht) hij
  exact ⟨hr_min_pos, z, hz_traj, hcont, hanti, fun t ht i j hij ↦
    hz_traj.collisionLowerBound_le_pairDist hm hc ha hσ_min hσ_symm hσ_ge ht hij, huniq⟩

/-- **Global Well-Posedness with Intrinsic Minimum Contact Distance**:
Eliminates the external $\sigma_{\min}$ parameter from `lemma_gwp_global_well_posedness` by setting
$\sigma_{\min} = \min_{i < j} \sigma_{ij} > 0$ whenever $\sigma_{ij} = \sigma_{ji} > 0$ for all
$i \ne j$. -/
theorem lemma_gwp_of_pos_contact (hN : 2 ≤ N)
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    {a : ℝ} (ha : 0 < a) {σ : Fin N → Fin N → ℝ}
    (hσ_symm : ∀ i j, σ i j = σ j i)
    (hσ_pos : ∀ i j, i ≠ j → 0 < σ i j)
    {z₀ : PhaseState N d} (hz₀ : IsCollisionFreeConfig z₀.1) :
    ∃ σ_min > 0,
      (∀ i j, i ≠ j → σ_min ≤ σ i j) ∧
      (∃ i₀ j₀ : Fin N, i₀ < j₀ ∧ σ_min = σ i₀ j₀) ∧
      0 < collisionLowerBound N a σ_min (totalEnergy m a σ z₀) ∧
      ∃ z : ℝ → PhaseState N d,
        IsLJGlobalTrajectory m c a σ z₀ z ∧
        ContinuousOn (fun t ↦ ljStateVectorField m c a σ (z t)) (Set.Ici 0) ∧
        AntitoneOn (fun t ↦ totalEnergy m a σ (z t)) (Set.Ici 0) ∧
        (∀ t ≥ 0, ∀ i j : Fin N, i ≠ j →
          collisionLowerBound N a σ_min (totalEnergy m a σ z₀) ≤ pairDist (z t).1 i j) ∧
        (∀ w : ℝ → PhaseState N d, w 0 = z₀ →
          (∀ t ≥ 0, IsCollisionFreeConfig (w t).1 ∧
            HasDerivWithinAt w (ljStateVectorField m c a σ (w t)) (Set.Ici 0) t) →
          Set.EqOn w z (Set.Ici 0)) := by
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
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hup (fun p : Fin N × Fin N ↦ σ p.1 p.2)
  obtain ⟨hr_pos, rest⟩ :=
    lemma_gwp_global_well_posedness hN hm hc ha hσ_min_pos hσ_symm hσ_ge hz₀
  exact ⟨σ_min, hσ_min_pos, hσ_ge, ⟨p₀.1, p₀.2, mem_upperPairs.mp hp₀, hp₀_eq⟩, hr_pos, rest⟩

/-- **Global Well-Posedness for Bubble-Radius Contact Distances**:
Specializes `lemma_gwp_of_pos_contact` to $\sigma_{ij} = (q_i + q_j)/2$ (`sigmaPair q`) for
strictly positive agent bubble radii $q_i > 0$. -/
theorem lemma_gwp_of_sigmaPair (hN : 2 ≤ N)
    {m c q : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i) (hq : ∀ i, 0 < q i)
    {a : ℝ} (ha : 0 < a) {z₀ : PhaseState N d} (hz₀ : IsCollisionFreeConfig z₀.1) :
    ∃ σ_min > 0,
      (∀ i j, i ≠ j → σ_min ≤ sigmaPair q i j) ∧
      (∃ i₀ j₀ : Fin N, i₀ < j₀ ∧ σ_min = sigmaPair q i₀ j₀) ∧
      0 < collisionLowerBound N a σ_min (totalEnergy m a (sigmaPair q) z₀) ∧
      ∃ z : ℝ → PhaseState N d,
        IsLJGlobalTrajectory m c a (sigmaPair q) z₀ z ∧
        ContinuousOn (fun t ↦ ljStateVectorField m c a (sigmaPair q) (z t)) (Set.Ici 0) ∧
        AntitoneOn (fun t ↦ totalEnergy m a (sigmaPair q) (z t)) (Set.Ici 0) ∧
        (∀ t ≥ 0, ∀ i j : Fin N, i ≠ j →
          collisionLowerBound N a σ_min (totalEnergy m a (sigmaPair q) z₀) ≤
            pairDist (z t).1 i j) ∧
        (∀ w : ℝ → PhaseState N d, w 0 = z₀ →
          (∀ t ≥ 0, IsCollisionFreeConfig (w t).1 ∧
            HasDerivWithinAt w (ljStateVectorField m c a (sigmaPair q) (w t)) (Set.Ici 0) t) →
          Set.EqOn w z (Set.Ici 0)) :=
  lemma_gwp_of_pos_contact hN hm hc ha (sigmaPair_comm q)
    (fun i j _ ↦ sigmaPair_pos hq i j) hz₀

/-- **Global Well-Posedness for $N \le 1$ Agents**:
When $N \le 1$, there are no distinct agent pairs ($i \ne j$), so every configuration is
collision-free, $U(\mathbf{x}) = 0$, and every initial phase state admits a unique global forward
solution on $[0, \infty)$ with non-increasing kinetic energy. -/
theorem lemma_gwp_global_well_posedness_trivial (hN : N ≤ 1)
    {m c : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 ≤ c i)
    (a : ℝ) (σ : Fin N → Fin N → ℝ) (z₀ : PhaseState N d) :
    IsCollisionFreeConfig z₀.1 ∧
    ∃ z : ℝ → PhaseState N d,
      IsLJGlobalTrajectory m c a σ z₀ z ∧
      ContinuousOn (fun t ↦ ljStateVectorField m c a σ (z t)) (Set.Ici 0) ∧
      AntitoneOn (fun t ↦ totalEnergy m a σ (z t)) (Set.Ici 0) ∧
      (∀ w : ℝ → PhaseState N d, w 0 = z₀ →
        (∀ t ≥ 0, IsCollisionFreeConfig (w t).1 ∧
          HasDerivWithinAt w (ljStateVectorField m c a σ (w t)) (Set.Ici 0) t) →
        Set.EqOn w z (Set.Ici 0)) := by
  have hcf_all : ∀ x : Config N d, IsCollisionFreeConfig x := fun x i j hij ↦
    (hij (Fin.ext (by omega))).elim
  have hσ_symm : ∀ i j : Fin N, σ i j = σ j i := fun i j ↦ by
    rw [Fin.ext (by omega : (i : ℕ) = j)]
  have hup_empty : upperPairs N = ∅ := by
    ext p
    simp only [mem_upperPairs, Finset.notMem_empty, iff_false, not_lt]
    exact Fin.le_iff_val_le_val.mpr (by omega)
  have hU_lb : ∀ x : Config N d, -(0 : ℝ) * (Nat.choose N 2 : ℝ) ≤ totalPotential a σ x :=
    fun x ↦ by simp [totalPotential_def, hup_empty]
  exact ⟨hcf_all z₀.1, existsUnique_global_ljTrajectory hm hc a le_rfl hσ_symm hU_lb
    isClosed_univ (fun x _ ↦ mem_collisionFreeSet_iff.mpr (hcf_all x)) (hcf_all z₀.1)
    fun _ _ _ _ _ _ ↦ trivial⟩

end GlobalWellPosedness

end Papers.arxiv_2605_01161

end
