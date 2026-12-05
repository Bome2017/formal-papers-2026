module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Feik, Nicolas Lanzetti, Saverio
   Bolognani, Florian Dörfler, Dario Paccagnan, "Strategically Robust Aggregative Games",
   arXiv:2604.23669 (v1), https://arxiv.org/abs/2604.23669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23669.Existence

/-!
# Proximal-Best Response Algorithm for Strategically Robust Wardrop Equilibria

This module formalizes Section II-D of *Strategically Robust
Aggregative Games* (`arXiv:2604.23669v1`):

1. **Proximal-best response objective and update step**: at iteration $t$, each player $i$ chooses
   $(x_{t+1}^i, \lambda_{t+1}^i) \in \tilde{\mathcal{X}}_\varepsilon^i = \mathcal{X}^i \times
   [0, M^i]$ minimizing $\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma(x_t)) +
   \frac{1}{2\rho} \|(x^i, \lambda^i) - (x_t^i, \lambda_t^i)\|^2$.
2. **Well-posedness of each step**: every profile $z_t$ admits at least one proximal-best response
   update $z_{t+1}$ under `IsConvexAggregativeGame` and `IsCompactAggregateSpace` for $p \ge 1$
   and $\varepsilon > 0$.
3. **Fixed-point and convergence theorems**: fixed points of the proximal-best response scheme for
   step size $\rho > 0$ coincide with standard pure Wardrop equilibria of $\mathcal{G}_\varepsilon$,
   and any convergent sequence of proximal-best response iterates limits to a pure strategically
   robust Wardrop equilibrium of $\mathcal{G}$.

## Main declarations

- `AggregativeGame.proximalBestResponseObjective`, `AggregativeGame.IsProximalBestResponseStep`,
  `AggregativeGame.convex_augmentedActionSet`.
- `AggregativeGame.exists_isProximalBestResponseStep`.
- `AggregativeGame.isWardropEquilibrium_augmentedGame_iff_isProximalBestResponseFixedPoint`.
- `AggregativeGame.isStrategicallyRobustWardropEquilibrium_of_isProximalBestResponseFixedPoint`.
- `AggregativeGame.isStrategicallyRobustWardropEquilibrium_of_tendsto_isProximalBestResponseStep`.

## Source correspondence

- `chapters/2_theory.tex`, `\label{sec:strategically_robust_wardrop_equilibrium:solution}`
  (Section II-D, lines 237–261).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2604_23669

namespace AggregativeGame

variable {N : ℕ} {E : Type*}

/-- Player $i$'s proximal-best response objective at iterate $z_t = (x_t^i, \lambda_t^i)$ and
aggregate $\sigma$, with step size $\rho > 0$:
$\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma) + \frac{1}{2\rho}
(\|x^i - x_t^i\|^2 + |\lambda^i - \lambda_t^i|^2)$. -/
def proximalBestResponseObjective [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Set E) (p ε ρ : ℝ) (i : Fin N) (z_t z : E × ℝ) (σ : E) : ℝ :=
  G.augmentedCost Xσ p ε i z σ + (1 / (2 * ρ)) * (‖z.1 - z_t.1‖ ^ 2 + |z.2 - z_t.2| ^ 2)

/-- Defining formula for `proximalBestResponseObjective`. -/
theorem proximalBestResponseObjective_def [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Set E) (p ε ρ : ℝ) (i : Fin N) (z_t z : E × ℝ) (σ : E) :
    G.proximalBestResponseObjective Xσ p ε ρ i z_t z σ =
      G.augmentedCost Xσ p ε i z σ +
        (1 / (2 * ρ)) * (‖z.1 - z_t.1‖ ^ 2 + |z.2 - z_t.2| ^ 2) := (rfl)

@[simp]
theorem proximalBestResponseObjective_self [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Set E) (p ε ρ : ℝ) (i : Fin N) (z_t : E × ℝ) (σ : E) :
    G.proximalBestResponseObjective Xσ p ε ρ i z_t z_t σ =
      G.augmentedCost Xσ p ε i z_t σ := by
  simp [proximalBestResponseObjective_def]

/-- Proximal-best response step relation: $z_{\mathrm{next}}$ minimizes each player $i$'s
`proximalBestResponseObjective` at aggregate $\sigma((z_t^1)_1, \ldots, (z_t^N)_1)$ over
$\tilde{\mathcal{X}}_\varepsilon^i = \mathcal{X}^i \times [0, M^i]$. -/
def IsProximalBestResponseStep [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Set E) (p ε ρ : ℝ) (z_t z_next : Fin N → E × ℝ) : Prop :=
  (∀ i : Fin N, z_next i ∈ G.augmentedActionSet Xσ p ε i) ∧
    ∀ i : Fin N, ∀ z_i ∈ G.augmentedActionSet Xσ p ε i,
      G.proximalBestResponseObjective Xσ p ε ρ i (z_t i) (z_next i)
        (G.aggregate (fun j ↦ (z_t j).1)) ≤
      G.proximalBestResponseObjective Xσ p ε ρ i (z_t i) z_i (G.aggregate (fun j ↦ (z_t j).1))

/-- Defining condition for `IsProximalBestResponseStep`. -/
theorem isProximalBestResponseStep_def [NormedAddCommGroup E] (G : AggregativeGame N E)
    (Xσ : Set E) (p ε ρ : ℝ) (z_t z_next : Fin N → E × ℝ) :
    G.IsProximalBestResponseStep Xσ p ε ρ z_t z_next ↔
      (∀ i : Fin N, z_next i ∈ G.augmentedActionSet Xσ p ε i) ∧
        ∀ i : Fin N, ∀ z_i ∈ G.augmentedActionSet Xσ p ε i,
          G.proximalBestResponseObjective Xσ p ε ρ i (z_t i) (z_next i)
            (G.aggregate (fun j ↦ (z_t j).1)) ≤
          G.proximalBestResponseObjective Xσ p ε ρ i (z_t i) z_i
            (G.aggregate (fun j ↦ (z_t j).1)) := (Iff.rfl)

/-- Under `IsConvexAggregativeGame`, each player's augmented action space
$\tilde{\mathcal{X}}_\varepsilon^i = \mathcal{X}^i \times [0, M^i]$ is convex. -/
theorem convex_augmentedActionSet [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) (Xσ : Set E) (p ε : ℝ)
    (i : Fin N) :
    Convex ℝ (G.augmentedActionSet Xσ p ε i) :=
  (hG.actionSet_convex i).prod (convex_Icc 0 (G.dualBound Xσ p ε i))

private lemma continuous_proximalBestResponseObjective [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p : ℝ} (hp : 1 ≤ p) (ε ρ : ℝ) (i : Fin N) :
    Continuous (fun q : ((E × ℝ) × (E × ℝ)) × E ↦
      G.proximalBestResponseObjective Xσ p ε ρ i q.1.1 q.1.2 q.2) := by
  simp_rw [proximalBestResponseObjective_def]
  have haug : Continuous (fun q : ((E × ℝ) × (E × ℝ)) × E ↦
      G.augmentedCost Xσ p ε i q.1.2 q.2) :=
    (G.continuous_augmentedCost hG hXσ.isCompact (hXσ.nonempty hG) hp ε i).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hdiff1 : Continuous (fun q : ((E × ℝ) × (E × ℝ)) × E ↦
      ‖q.1.2.1 - q.1.1.1‖ ^ 2) :=
    (((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub
      (continuous_fst.comp (continuous_fst.comp continuous_fst))).norm).pow 2
  have hdiff2 : Continuous (fun q : ((E × ℝ) × (E × ℝ)) × E ↦
      |q.1.2.2 - q.1.1.2| ^ 2) :=
    (((continuous_snd.comp (continuous_snd.comp continuous_fst)).sub
      (continuous_snd.comp (continuous_fst.comp continuous_fst))).abs).pow 2
  exact haug.add (continuous_const.mul (hdiff1.add hdiff2))

/-- **Existence of proximal-best response updates**: for any convex aggregative game $\mathcal{G}$,
compact aggregate space $\mathcal{X}_\sigma$, $p \ge 1$, $\varepsilon > 0$, step size $\rho$, and
current profile $z_t$, there exists a joint proximal-best response update $z_{\mathrm{next}}$. -/
theorem exists_isProximalBestResponseStep [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    (ρ : ℝ) (z_t : Fin N → E × ℝ) :
    ∃ z_next : Fin N → E × ℝ, G.IsProximalBestResponseStep Xσ p ε ρ z_t z_next := by
  classical
  let σ_t : E := G.aggregate (fun j ↦ (z_t j).1)
  have hex (i : Fin N) : ∃ w_i ∈ G.augmentedActionSet Xσ p ε i,
      IsMinOn (fun w : E × ℝ ↦ G.proximalBestResponseObjective Xσ p ε ρ i (z_t i) w σ_t)
        (G.augmentedActionSet Xσ p ε i) w_i := by
    have hcomp : IsCompact (G.augmentedActionSet Xσ p ε i) :=
      (hG.actionSet_compact i).prod isCompact_Icc
    have hne : (G.augmentedActionSet Xσ p ε i).Nonempty :=
      (hG.actionSet_nonempty i).prod (Set.nonempty_Icc.mpr (G.dualBound_nonneg hG hXσ p hε i))
    have hcont : Continuous
        (fun w : E × ℝ ↦ G.proximalBestResponseObjective Xσ p ε ρ i (z_t i) w σ_t) :=
      (G.continuous_proximalBestResponseObjective hG hXσ hp ε ρ i).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    exact hcomp.exists_isMinOn hne hcont.continuousOn
  choose z_next hz_mem hz_min using hex
  exact ⟨z_next, hz_mem, fun i z_i hz_i ↦ isMinOn_iff.mp (hz_min i) z_i hz_i⟩

/-- **Fixed-point characterization of proximal-best responses**: for $\rho > 0$ and $p \ge 1$,
$z_W$ is a fixed point of the proximal-best response update
(`G.IsProximalBestResponseStep Xσ p ε ρ zW zW`) if and only if $z_W$ is a standard pure Wardrop
equilibrium of the augmented game `G.augmentedGame Xσ p ε`. -/
theorem isWardropEquilibrium_augmentedGame_iff_isProximalBestResponseFixedPoint
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p : ℝ} (hp : 1 ≤ p) (ε : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (zW : Fin N → E × ℝ) :
    (G.augmentedGame Xσ p ε).IsWardropEquilibrium zW ↔
      G.IsProximalBestResponseStep Xσ p ε ρ zW zW := by
  rw [isWardropEquilibrium_def, mem_jointActionSet_iff, isProximalBestResponseStep_def]
  simp only [augmentedGame_actionSet, augmentedGame_aggregate, augmentedGame_cost]
  refine and_congr_right fun hzW ↦ forall_congr' fun i ↦ ?_
  let σW : E := G.aggregate (fun j ↦ (zW j).1)
  constructor
  · intro hle z_i hz_i
    change G.proximalBestResponseObjective Xσ p ε ρ i (zW i) (zW i) σW ≤
      G.proximalBestResponseObjective Xσ p ε ρ i (zW i) z_i σW
    rw [proximalBestResponseObjective_self, proximalBestResponseObjective_def]
    have hcost : G.augmentedCost Xσ p ε i (zW i) σW ≤ G.augmentedCost Xσ p ε i z_i σW :=
      hle z_i hz_i
    have hpen : 0 ≤ (1 / (2 * ρ)) * (‖z_i.1 - (zW i).1‖ ^ 2 + |z_i.2 - (zW i).2| ^ 2) :=
      mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  · intro hprox z_i hz_i
    change G.augmentedCost Xσ p ε i (zW i) σW ≤ G.augmentedCost Xσ p ε i z_i σW
    have hconv := G.convexOn_augmentedCost hG hXσ.isCompact (hXσ.nonempty hG) hp ε i σW
    let C : ℝ := (1 / (2 * ρ)) * (‖z_i.1 - (zW i).1‖ ^ 2 + |z_i.2 - (zW i).2| ^ 2)
    have hC_nonneg : 0 ≤ C :=
      mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h_for_t : ∀ t : ℝ, 0 < t → t ≤ 1 →
        G.augmentedCost Xσ p ε i (zW i) σW ≤ G.augmentedCost Xσ p ε i z_i σW + t * C := by
      intro t ht0 ht1
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
      let z_t : E × ℝ := (1 - t) • zW i + t • z_i
      have hz_t : z_t ∈ G.augmentedActionSet Xσ p ε i := hconv.1 (hzW i) hz_i h1t ht0.le hsum
      have hstep : G.proximalBestResponseObjective Xσ p ε ρ i (zW i) (zW i) σW ≤
          G.proximalBestResponseObjective Xσ p ε ρ i (zW i) z_t σW := hprox z_t hz_t
      rw [proximalBestResponseObjective_self, proximalBestResponseObjective_def] at hstep
      have hconv_t := hconv.2 (hzW i) hz_i h1t ht0.le hsum
      simp only [smul_eq_mul] at hconv_t
      have hdiff1 : z_t.1 - (zW i).1 = t • (z_i.1 - (zW i).1) := by
        change ((1 - t) • (zW i).1 + t • z_i.1) - (zW i).1 = t • (z_i.1 - (zW i).1)
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hdiff2 : z_t.2 - (zW i).2 = t * (z_i.2 - (zW i).2) := by
        change ((1 - t) • (zW i).2 + t • z_i.2) - (zW i).2 = t * (z_i.2 - (zW i).2)
        simp only [smul_eq_mul]
        ring
      have hpen_t : (1 / (2 * ρ)) * (‖z_t.1 - (zW i).1‖ ^ 2 + |z_t.2 - (zW i).2| ^ 2) =
          t ^ 2 * C := by
        rw [hdiff1, hdiff2, norm_smul, abs_mul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
        dsimp only [C]; ring
      rw [hpen_t] at hstep
      have hcomb : t * G.augmentedCost Xσ p ε i (zW i) σW ≤
          t * (G.augmentedCost Xσ p ε i z_i σW + t * C) := by
        dsimp only [z_t] at hstep
        nlinarith [hstep, hconv_t]
      exact le_of_mul_le_mul_left hcomb ht0
    by_contra! hlt
    let δ : ℝ := G.augmentedCost Xσ p ε i (zW i) σW - G.augmentedCost Xσ p ε i z_i σW
    have hδ : 0 < δ := sub_pos.mpr hlt
    let t : ℝ := min 1 (δ / (2 * (C + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
    have ht1 : t ≤ 1 := min_le_left 1 _
    have ht_bound : t ≤ δ / (2 * (C + 1)) := min_le_right 1 _
    have hC1_pos : 0 < C + 1 := by linarith
    have htC : t * C < δ := by
      calc t * C ≤ t * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ ≤ (δ / (2 * (C + 1))) * (C + 1) := mul_le_mul_of_nonneg_right ht_bound hC1_pos.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hle := h_for_t t ht0 ht1
    dsimp only [δ] at htC
    linarith

/-- If $z_W = ((x_W^1, \lambda^1), \ldots, (x_W^N, \lambda^N))$ is a fixed point of the
proximal-best response algorithm with step size $\rho > 0$ and $\varepsilon > 0$, then its primal
action profile $(x_W^1, \ldots, x_W^N)$ is a pure strategically robust Wardrop equilibrium of
$\mathcal{G}$. -/
theorem isStrategicallyRobustWardropEquilibrium_of_isProximalBestResponseFixedPoint
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    {ρ : ℝ} (hρ : 0 < ρ) {zW : Fin N → E × ℝ}
    (hfix : G.IsProximalBestResponseStep Xσ p ε ρ zW zW) :
    G.IsStrategicallyRobustWardropEquilibrium Xσ p ε (fun i ↦ (zW i).1) := by
  have hW : (G.augmentedGame Xσ p ε).IsWardropEquilibrium zW :=
    (G.isWardropEquilibrium_augmentedGame_iff_isProximalBestResponseFixedPoint
      hG hXσ hp ε hρ zW).mpr hfix
  rw [G.isStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame_isWardropEquilibrium
    hG hXσ hp hε]
  refine ⟨fun i ↦ (zW i).2, fun i ↦ (hfix.1 i).2, ?_⟩
  simpa using hW

/-- **Convergence of the proximal-best response algorithm (Section II-D)**: if a sequence of
iterates $z_t = ((x_t^1, \lambda_t^1), \ldots, (x_t^N, \lambda_t^N))$ satisfies the proximal-best
response update at every step $t \in \mathbb{N}$ (with $\rho > 0$, $p \ge 1$, $\varepsilon > 0$) and
converges to $z_{\lim} = ((x_{\lim}^1, \lambda_{\lim}^1), \ldots, (x_{\lim}^N, \lambda_{\lim}^N))$,
then $(x_{\lim}^1, \ldots, x_{\lim}^N)$ is a pure strategically robust Wardrop equilibrium of
$\mathcal{G}$. -/
theorem isStrategicallyRobustWardropEquilibrium_of_tendsto_isProximalBestResponseStep
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    {ρ : ℝ} (hρ : 0 < ρ) {z : ℕ → Fin N → E × ℝ}
    (hstep : ∀ t : ℕ, G.IsProximalBestResponseStep Xσ p ε ρ (z t) (z (t + 1)))
    {z_lim : Fin N → E × ℝ} (htend : Tendsto z atTop (𝓝 z_lim)) :
    G.IsStrategicallyRobustWardropEquilibrium Xσ p ε (fun i ↦ (z_lim i).1) := by
  have htend_i (i : Fin N) : Tendsto (fun t ↦ z t i) atTop (𝓝 (z_lim i)) :=
    (tendsto_pi_nhds.mp htend) i
  have hclosed (i : Fin N) : IsClosed (G.augmentedActionSet Xσ p ε i) :=
    ((hG.actionSet_compact i).prod isCompact_Icc).isClosed
  have hz_lim_mem (i : Fin N) : z_lim i ∈ G.augmentedActionSet Xσ p ε i :=
    (hclosed i).mem_of_tendsto ((htend_i i).comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun t ↦ (hstep t).1 i)
  let u : ℕ → Fin N → E := fun t j ↦ (z (t + 1) j).1
  let u_lim : Fin N → E := fun j ↦ (z_lim j).1
  have hu_mem (t : ℕ) : u t ∈ G.jointActionSet := fun j _ ↦ ((hstep t).1 j).1
  have hu_lim_mem : u_lim ∈ G.jointActionSet := fun j _ ↦ (hz_lim_mem j).1
  have hu_tend : Tendsto u atTop (𝓝 u_lim) := tendsto_pi_nhds.mpr fun j ↦
    continuous_fst.continuousAt.tendsto.comp ((htend_i j).comp (tendsto_add_atTop_nat 1))
  have hu_within : Tendsto u atTop (𝓝[G.jointActionSet] u_lim) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend (Eventually.of_forall hu_mem)
  have hσ_tend : Tendsto (fun t ↦ G.aggregate (u t)) atTop (𝓝 (G.aggregate u_lim)) :=
    (hG.aggregate_continuousOn u_lim hu_lim_mem).tendsto.comp hu_within
  have hcont_obj (i : Fin N) : Continuous (fun q : ((E × ℝ) × (E × ℝ)) × E ↦
      G.proximalBestResponseObjective Xσ p ε ρ i q.1.1 q.1.2 q.2) :=
    G.continuous_proximalBestResponseObjective hG hXσ hp ε ρ i
  have hfix : G.IsProximalBestResponseStep Xσ p ε ρ z_lim z_lim := by
    refine ⟨hz_lim_mem, fun i w hw ↦ ?_⟩
    have ht1 : Tendsto (fun t ↦ z (t + 1) i) atTop (𝓝 (z_lim i)) :=
      (htend_i i).comp (tendsto_add_atTop_nat 1)
    have ht2 : Tendsto (fun t ↦ z (t + 2) i) atTop (𝓝 (z_lim i)) :=
      (htend_i i).comp (tendsto_add_atTop_nat 2)
    have hlhs_pair : Tendsto
        (fun t ↦ ((z (t + 1) i, z (t + 2) i), G.aggregate (u t))) atTop
        (𝓝 ((z_lim i, z_lim i), G.aggregate u_lim)) :=
      (ht1.prodMk_nhds ht2).prodMk_nhds hσ_tend
    have hrhs_pair : Tendsto
        (fun t ↦ ((z (t + 1) i, w), G.aggregate (u t))) atTop
        (𝓝 ((z_lim i, w), G.aggregate u_lim)) :=
      (ht1.prodMk_nhds tendsto_const_nhds).prodMk_nhds hσ_tend
    exact le_of_tendsto_of_tendsto
      (((hcont_obj i).continuousAt (x := ((z_lim i, z_lim i), G.aggregate u_lim))).tendsto.comp
        hlhs_pair)
      (((hcont_obj i).continuousAt (x := ((z_lim i, w), G.aggregate u_lim))).tendsto.comp
        hrhs_pair)
      (Eventually.of_forall fun t ↦ (hstep (t + 1)).2 i w hw)
  exact G.isStrategicallyRobustWardropEquilibrium_of_isProximalBestResponseFixedPoint
    hG hXσ hp hε hρ hfix

end AggregativeGame

export AggregativeGame (proximalBestResponseObjective proximalBestResponseObjective_def
  proximalBestResponseObjective_self IsProximalBestResponseStep isProximalBestResponseStep_def
  convex_augmentedActionSet exists_isProximalBestResponseStep
  isWardropEquilibrium_augmentedGame_iff_isProximalBestResponseFixedPoint
  isStrategicallyRobustWardropEquilibrium_of_isProximalBestResponseFixedPoint
  isStrategicallyRobustWardropEquilibrium_of_tendsto_isProximalBestResponseStep)

end Papers.arxiv_2604_23669

end

end
