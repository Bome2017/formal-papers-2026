module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Jennetten, Bhargav R. Karamched, "On
   the Road Again: How the $N$-Lane TASEP and Local Reservoirs Drive Jamming in Axonal
   Transport", arXiv:2610.28952 (v1), https://arxiv.org/abs/2610.28952v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import PaperLib.Analysis.PDE.ConservationLaw
public import Papers.arxiv_2610_28952.MultiTrackReduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Saddle-Node Boundary Bifurcation, Shock Destabilization, and Jamming Phase Diagram

Formalizes the alternate-boundary $N$-track TASEP coupled to a localized somatic reservoir at the
left boundary, its subcritical saddle-node boundary bifurcation at $\alpha = N/4$, unbounded
off-track reservoir buildup above capacity, characteristic wave and Rankine–Hugoniot shock
velocities for the reduced conservation law, shock-driven destabilization of the stable left
equilibrium, the alternate-boundary phase diagram (`LD`, `C/HD`, `C/MC`) and steady-state bulk
fluxes, neurodegenerative microtubule-loss tipping points, spatial track-heterogeneity
bottlenecks, and the concrete simulation benchmark under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_28952.reservoirEntryMove`,
  `Papers.arxiv_2610_28952.multiTrackTotalParticles_reservoirEntryMove`,
  `Papers.arxiv_2610_28952.altRightBoundaryDensity`: localized somatic buffer injection into
  $n_0^0$ (increasing total particle count unconditionally) and clamped right-boundary equilibrium
  density $\max(0, 1 - \beta)$.
- `Papers.arxiv_2610_28952.altLeftBoundaryDrift`,
  `Papers.arxiv_2610_28952.altLeftEquilibriumMinus`,
  `Papers.arxiv_2610_28952.altLeftEquilibriumPlus`,
  `Papers.arxiv_2610_28952.altLeftBoundary_subcritical_saddleNode`,
  `Papers.arxiv_2610_28952.tendsto_offTrackReservoir_atTop_of_supercritical`: left-boundary
  normal form $\alpha - N\bar{\rho}_0(1 - \bar{\rho}_0)$, stable/unstable branches
  $\bar{\rho}_\pm$, canonical subcritical saddle-node bifurcation at
  $(\alpha, \bar{\rho}_0) = (N/4, 1/2)$ via `Bifurcation.exists_saddleNode_subcritical`, and
  unbounded off-track reservoir growth $\rho_0(\tau) \to +\infty$ for $\alpha > N/4$.
- `Papers.arxiv_2610_28952.multiTrackWaveVelocity`,
  `Papers.arxiv_2610_28952.multiTrackShockVelocity`,
  `Papers.arxiv_2610_28952.deriv_isotropicFlux_totalDensityFromOnTrack`,
  `Papers.arxiv_2610_28952.rankineHugoniotSpeed_isotropicFlux_eq_shockVelocity`,
  `Papers.arxiv_2610_28952.altShock_destabilizes_iff`: characteristic wave speed
  $v_g = \Phi'(\rho)$ and Rankine–Hugoniot shock speed $v_s$ derived from `isotropicFlux` and
  `TauCeti.PDE.rankineHugoniotSpeed`, together with the shock-driven destabilization criterion
  $1 - \beta > \bar{\rho}_+ \iff \beta < \bar{\rho}_-$.
- `Papers.arxiv_2610_28952.IsAltBoundaryLD`, `Papers.arxiv_2610_28952.IsAltBoundaryCHD`,
  `Papers.arxiv_2610_28952.IsAltBoundaryCMC`,
  `Papers.arxiv_2610_28952.altCriticalProductionRate`,
  `Papers.arxiv_2610_28952.isLUB_altBoundaryLD_flux`: disjointness and trichotomy of the
  alternate-boundary phase diagram, characterization of `LD` via
  $\alpha < \alpha_{\mathrm{crit}}$, least-upper-bound capacity theorem, and steady-state bulk
  flux formulas across all three phases.
- `Papers.arxiv_2610_28952.neurodegenerative_track_loss_jamming`,
  `Papers.arxiv_2610_28952.spatial_heterogeneity_bottleneck_jamming`,
  `Papers.arxiv_2610_28952.benchmark_fig3_isAltBoundaryCHD`: neurodegenerative track-degradation
  phase transition, $N_1 > N_2$ spatial bottleneck congestion, and simulation parameter benchmark
  $(N, \alpha, \beta) = (4, 4/5, 1/5)$.

## Source correspondence

- `main_JPCL.tex` (`arXiv:2610.28952v1`), lines 162--204 and Fig. 3
  (`MEGA_ALTERNATE_DIAGRAM.png`, panels A--F):
  - Localized somatic buffer injection into $n_0^0$ (line 162) and clamped right-boundary density
    $\max(0, 1 - \beta)$ (line 170): `reservoirEntryMove`, `altRightBoundaryDensity`.
  - Eq. (15) (`eq:lbound_alt`, line 172) and Eq. (16) (`eq:ss_vals`, line 178), Fig. 3A--C, and
    line 190: `altLeftBoundaryDrift`, `altLeftEquilibriumMinus`, `altLeftEquilibriumPlus`,
    `altLeftBoundary_subcritical_saddleNode`, `tendsto_offTrackReservoir_atTop_of_supercritical`.
  - Eq. (17) (`eq:vg`, line 182), Eq. (18) (`eq:vs`, line 183), and Eq. (19) (`eq:beta_boundary`,
    lines 185--189): `multiTrackWaveVelocity`, `multiTrackShockVelocity`,
    `deriv_isotropicFlux_totalDensityFromOnTrack`,
    `rankineHugoniotSpeed_isotropicFlux_eq_shockVelocity`, `altShock_destabilizes_iff`.
  - Alternate-boundary phase diagram and bulk fluxes (lines 192--195, Fig. 3D): `IsAltBoundaryLD`,
    `IsAltBoundaryCHD`, `IsAltBoundaryCMC`, `altCriticalProductionRate`,
    `isLUB_altBoundaryLD_flux`, `altBoundaryLD_bulkFlux`, `altBoundaryCHD_bulkFlux`,
    `altBoundaryCMC_bulkFlux`.
  - Spatial track heterogeneity $N_1 > N_2$ (line 196) and neurodegenerative microtubule loss
    (lines 198--203): `spatial_heterogeneity_bottleneck_jamming`,
    `neurodegenerative_track_loss_jamming`.
  - Simulation parameters $N = 4, \alpha = 0.8, \beta = 0.2$ (Fig. 3E--F, line 166):
    `benchmark_fig3_isAltBoundaryCHD`, `benchmark_fig3_shock_destabilization`.
-/

public section

namespace Papers.arxiv_2610_28952

open ProbabilityTheory Set Filter
open scoped Topology

section MicroscopicBufferAndRightBoundary

/-- Localized somatic buffer injection move placing a new particle directly into the off-track
reservoir $n_0^0$ at site $0$, leaving all active-track occupancies unchanged. -/
def reservoirEntryMove {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N) :
    MultiTrackConfig M N :=
  (Function.update cfg.1 ⟨0, hM⟩ (cfg.1 ⟨0, hM⟩ + 1), cfg.2)

lemma reservoirEntryMove_def {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N) :
    reservoirEntryMove hM cfg = (Function.update cfg.1 ⟨0, hM⟩ (cfg.1 ⟨0, hM⟩ + 1), cfg.2) := by
  rfl

@[simp, grind =]
lemma reservoirEntryMove_apply {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N) :
    reservoirEntryMove hM cfg = (Function.update cfg.1 ⟨0, hM⟩ (cfg.1 ⟨0, hM⟩ + 1), cfg.2) := by
  rfl

/-- Somatic reservoir injection unconditionally increases the total particle number by $1$,
regardless of whether the active tracks at site $0$ are occupied or full. -/
theorem multiTrackTotalParticles_reservoirEntryMove {M N : ℕ} (hM : 0 < M)
    (cfg : MultiTrackConfig M N) :
    multiTrackTotalParticles (reservoirEntryMove hM cfg) = multiTrackTotalParticles cfg + 1 := by
  rw [multiTrackTotalParticles_apply, multiTrackTotalParticles_apply, reservoirEntryMove_apply]
  have hsum : (∑ i : Fin M, Function.update cfg.1 ⟨0, hM⟩ (cfg.1 ⟨0, hM⟩ + 1) i) =
      (∑ i : Fin M, cfg.1 i) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hM⟩),
      ← Finset.add_sum_erase Finset.univ cfg.1 (Finset.mem_univ ⟨0, hM⟩),
      Function.update_self,
      Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
    omega
  dsimp only
  omega

/-- Clamped right-boundary equilibrium on-track density $\max(0, 1 - \beta)$, equal to $1 - \beta$
for exit rates $\beta \le 1$ and clamped at $0$ when $\beta \ge 1$. -/
def altRightBoundaryDensity (β : ℝ) : ℝ :=
  max 0 (1 - β)

lemma altRightBoundaryDensity_def (β : ℝ) :
    altRightBoundaryDensity β = max 0 (1 - β) := by rfl

@[simp, grind =]
lemma altRightBoundaryDensity_apply (β : ℝ) :
    altRightBoundaryDensity β = max 0 (1 - β) := by rfl

/-- For exit rates $\beta \le 1$, the right-boundary equilibrium density equals $1 - \beta$. -/
theorem altRightBoundaryDensity_of_le_one {β : ℝ} (hβ : β ≤ 1) :
    altRightBoundaryDensity β = 1 - β := by
  rw [altRightBoundaryDensity_apply]
  exact max_eq_right (by linarith)

/-- For fast exit rates $\beta \ge 1$, the right-boundary density is clamped at $0$. -/
theorem altRightBoundaryDensity_of_one_le {β : ℝ} (hβ : 1 ≤ β) :
    altRightBoundaryDensity β = 0 := by
  rw [altRightBoundaryDensity_apply]
  exact max_eq_left (by linarith)

/-- For $\beta \ge 0$, the clamped right-boundary equilibrium density lies in $[0, 1]$. -/
theorem altRightBoundaryDensity_mem_Icc {β : ℝ} (hβ : 0 ≤ β) :
    altRightBoundaryDensity β ∈ Icc 0 1 := by
  rw [altRightBoundaryDensity_apply]
  exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩

/-- For $\beta > 0$, the clamped right-boundary equilibrium density lies strictly below $1$, hence
in $[0, 1)$. -/
theorem altRightBoundaryDensity_mem_Ico {β : ℝ} (hβ : 0 < β) :
    altRightBoundaryDensity β ∈ Ico 0 1 := by
  rw [altRightBoundaryDensity_apply]
  exact ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩

end MicroscopicBufferAndRightBoundary

section LeftBoundarySaddleNode

/-- Left-boundary macroscopic drift $\alpha - N\bar{\rho}_0(1 - \bar{\rho}_0)$ balancing somatic
reservoir injection $\alpha$ against total outgoing active-track hop flux. -/
def altLeftBoundaryDrift (N : ℕ) (α ρbar₀ : ℝ) : ℝ :=
  α - (N : ℝ) * tasepFlux ρbar₀

lemma altLeftBoundaryDrift_def (N : ℕ) (α ρbar₀ : ℝ) :
    altLeftBoundaryDrift N α ρbar₀ = α - (N : ℝ) * tasepFlux ρbar₀ := by rfl

@[simp, grind =]
lemma altLeftBoundaryDrift_apply (N : ℕ) (α ρbar₀ : ℝ) :
    altLeftBoundaryDrift N α ρbar₀ = α - (N : ℝ) * tasepFlux ρbar₀ := by rfl

/-- Lower (linearly stable) left-boundary equilibrium branch
$\bar{\rho}_- = \frac{1}{2}(1 - \sqrt{1 - 4\alpha / N})$. -/
noncomputable def altLeftEquilibriumMinus (N : ℕ) (α : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * α / (N : ℝ))) / 2

lemma altLeftEquilibriumMinus_def (N : ℕ) (α : ℝ) :
    altLeftEquilibriumMinus N α = (1 - Real.sqrt (1 - 4 * α / (N : ℝ))) / 2 := by rfl

@[simp, grind =]
lemma altLeftEquilibriumMinus_apply (N : ℕ) (α : ℝ) :
    altLeftEquilibriumMinus N α = (1 - Real.sqrt (1 - 4 * α / (N : ℝ))) / 2 := by rfl

/-- Upper (linearly unstable) left-boundary equilibrium branch
$\bar{\rho}_+ = \frac{1}{2}(1 + \sqrt{1 - 4\alpha / N})$. -/
noncomputable def altLeftEquilibriumPlus (N : ℕ) (α : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * α / (N : ℝ))) / 2

lemma altLeftEquilibriumPlus_def (N : ℕ) (α : ℝ) :
    altLeftEquilibriumPlus N α = (1 + Real.sqrt (1 - 4 * α / (N : ℝ))) / 2 := by rfl

@[simp, grind =]
lemma altLeftEquilibriumPlus_apply (N : ℕ) (α : ℝ) :
    altLeftEquilibriumPlus N α = (1 + Real.sqrt (1 - 4 * α / (N : ℝ))) / 2 := by rfl

/-- Particle-hole symmetry sum $\bar{\rho}_- + \bar{\rho}_+ = 1$ of the two left-boundary
equilibrium branches. -/
theorem altLeftEquilibrium_sum (N : ℕ) (α : ℝ) :
    altLeftEquilibriumMinus N α + altLeftEquilibriumPlus N α = 1 := by
  rw [altLeftEquilibriumMinus_apply, altLeftEquilibriumPlus_apply]
  ring

/-- Below the critical capacity ($\alpha < N / 4$), the two equilibrium branches straddle $1 / 2$
strictly: $\bar{\rho}_- < 1 / 2 < \bar{\rho}_+$. -/
theorem altLeftEquilibrium_lt {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : α < (N : ℝ) / 4) :
    altLeftEquilibriumMinus N α < 1 / 2 ∧ 1 / 2 < altLeftEquilibriumPlus N α := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdisc : 0 < 1 - 4 * α / (N : ℝ) := by
    have hlt : 4 * α / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by linarith)
    linarith
  have hsqrt : 0 < Real.sqrt (1 - 4 * α / (N : ℝ)) := Real.sqrt_pos.mpr hdisc
  rw [altLeftEquilibriumMinus_apply, altLeftEquilibriumPlus_apply]
  exact ⟨by linarith, by linarith⟩

/-- Physical $[0, 1]$ bounds for the left-boundary equilibrium branches when
$0 \le \alpha \le N / 4$, with strict interiority $0 < \bar{\rho}_-$ and $\bar{\rho}_+ < 1$ when
$0 < \alpha < N / 4$. -/
theorem altLeftEquilibrium_mem_Icc {N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα : α ≤ (N : ℝ) / 4) :
    (0 ≤ altLeftEquilibriumMinus N α ∧ altLeftEquilibriumPlus N α ≤ 1) ∧
      (0 < α → α < (N : ℝ) / 4 →
        0 < altLeftEquilibriumMinus N α ∧ altLeftEquilibriumPlus N α < 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hquot_nn : 0 ≤ 4 * α / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
  have hdisc_nn : 0 ≤ 1 - 4 * α / (N : ℝ) := by
    have hle : 4 * α / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith)
    linarith
  have hsqrt_le : Real.sqrt (1 - 4 * α / (N : ℝ)) ≤ 1 :=
    calc Real.sqrt (1 - 4 * α / (N : ℝ))
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  refine ⟨?_, fun hα_pos _ ↦ ?_⟩
  · rw [altLeftEquilibriumMinus_apply, altLeftEquilibriumPlus_apply]
    exact ⟨by linarith, by linarith⟩
  · have hquot_pos : 0 < 4 * α / (N : ℝ) := div_pos (by linarith) hN_pos
    have hsqrt_lt : Real.sqrt (1 - 4 * α / (N : ℝ)) < 1 :=
      calc Real.sqrt (1 - 4 * α / (N : ℝ))
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hdisc_nn (by linarith)
        _ = 1 := Real.sqrt_one
    rw [altLeftEquilibriumMinus_apply, altLeftEquilibriumPlus_apply]
    exact ⟨by linarith, by linarith⟩

/-- Quadratic factorization of the left-boundary drift for $\alpha \le N / 4$:
$\alpha - N r(1 - r) = N(r - \bar{\rho}_-)(r - \bar{\rho}_+)$. -/
theorem altLeftBoundaryDrift_factorization {N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    (hα : α ≤ (N : ℝ) / 4) (r : ℝ) :
    altLeftBoundaryDrift N α r =
      (N : ℝ) * (r - altLeftEquilibriumMinus N α) * (r - altLeftEquilibriumPlus N α) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hdisc : 0 ≤ 1 - 4 * α / (N : ℝ) := by
    have hle : 4 * α / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith)
    linarith
  have hsq : Real.sqrt (1 - 4 * α / (N : ℝ)) ^ 2 = 1 - 4 * α / (N : ℝ) := Real.sq_sqrt hdisc
  rw [altLeftBoundaryDrift_apply, tasepFlux_def, altLeftEquilibriumMinus_apply,
    altLeftEquilibriumPlus_apply]
  calc α - (N : ℝ) * (r * (1 - r))
    _ = (N : ℝ) * ((r - 1 / 2) ^ 2 - (1 - 4 * α / (N : ℝ)) / 4) := by field_simp [hN_ne]; ring
    _ = (N : ℝ) * ((r - 1 / 2) ^ 2 - Real.sqrt (1 - 4 * α / (N : ℝ)) ^ 2 / 4) := by rw [hsq]
    _ = (N : ℝ) * (r - (1 - Real.sqrt (1 - 4 * α / (N : ℝ))) / 2) *
          (r - (1 + Real.sqrt (1 - 4 * α / (N : ℝ))) / 2) := by ring

/-- For $\alpha \le N / 4$, the left-boundary drift vanishes if and only if $r = \bar{\rho}_-$ or
$r = \bar{\rho}_+$. -/
theorem altLeftBoundaryDrift_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    (hα : α ≤ (N : ℝ) / 4) (r : ℝ) :
    altLeftBoundaryDrift N α r = 0 ↔
      r = altLeftEquilibriumMinus N α ∨ r = altLeftEquilibriumPlus N α := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [altLeftBoundaryDrift_factorization hN hα r, mul_assoc, mul_eq_zero_iff_left hN_ne,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Derivative of the left-boundary drift with respect to on-track boundary density
$\bar{\rho}_0$. -/
theorem hasDerivAt_altLeftBoundaryDrift (N : ℕ) (α r : ℝ) :
    HasDerivAt (altLeftBoundaryDrift N α) ((N : ℝ) * (2 * r - 1)) r := by
  have heq : altLeftBoundaryDrift N α = fun y ↦ α - (N : ℝ) * (y * (1 - y)) :=
    funext fun y ↦ by rw [altLeftBoundaryDrift_apply, tasepFlux_def]
  rw [heq]
  have hd_flux : HasDerivAt (fun y ↦ y * (1 - y)) (1 * (1 - r) + r * (0 - 1)) r :=
    (hasDerivAt_id r).mul ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r))
  convert (hasDerivAt_const r α).sub (hd_flux.const_mul (N : ℝ)) using 1
  ring

/-- Linear stability of $\bar{\rho}_-$, linear instability of $\bar{\rho}_+$, negative drift on
$(\bar{\rho}_-, \bar{\rho}_+)$, and positive runaway drift below $\bar{\rho}_-$ or above
$\bar{\rho}_+$ for $\alpha < N / 4$. -/
theorem altLeftBoundaryDrift_stability_and_sign {N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    (hα : α < (N : ℝ) / 4) :
    deriv (altLeftBoundaryDrift N α) (altLeftEquilibriumMinus N α) < 0 ∧
      0 < deriv (altLeftBoundaryDrift N α) (altLeftEquilibriumPlus N α) ∧
      (∀ r ∈ Ioo (altLeftEquilibriumMinus N α) (altLeftEquilibriumPlus N α),
        altLeftBoundaryDrift N α r < 0) ∧
      (∀ r : ℝ, r < altLeftEquilibriumMinus N α ∨ altLeftEquilibriumPlus N α < r →
        0 < altLeftBoundaryDrift N α r) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨hminus, hplus⟩ := altLeftEquilibrium_lt hN hα
  refine ⟨?_, ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [(hasDerivAt_altLeftBoundaryDrift N α _).deriv]
    nlinarith
  · rw [(hasDerivAt_altLeftBoundaryDrift N α _).deriv]
    nlinarith
  · rw [altLeftBoundaryDrift_factorization hN hα.le r]
    have h1 : 0 < (N : ℝ) * (r - altLeftEquilibriumMinus N α) :=
      mul_pos hN_pos (by linarith [hr.1])
    nlinarith [hr.2]
  · rw [altLeftBoundaryDrift_factorization hN hα.le r]
    rcases hr with hlt | hgt
    · have h1 : (N : ℝ) * (r - altLeftEquilibriumMinus N α) < 0 :=
        mul_neg_of_pos_of_neg hN_pos (by linarith)
      have h2 : r - altLeftEquilibriumPlus N α < 0 := by linarith
      nlinarith
    · have h1 : 0 < (N : ℝ) * (r - altLeftEquilibriumMinus N α) :=
        mul_pos hN_pos (by linarith)
      have h2 : 0 < r - altLeftEquilibriumPlus N α := by linarith
      nlinarith

/-- At the critical production rate $\alpha = N / 4$, the stable and unstable branches collide at
$1 / 2$ and the left-boundary drift reduces to the double-root normal form $N(r - 1/2)^2$. -/
theorem altLeftBoundary_at_critical {N : ℕ} (hN : 1 ≤ N) :
    altLeftEquilibriumMinus N ((N : ℝ) / 4) = 1 / 2 ∧
      altLeftEquilibriumPlus N ((N : ℝ) / 4) = 1 / 2 ∧
      (∀ r : ℝ, altLeftBoundaryDrift N ((N : ℝ) / 4) r = (N : ℝ) * (r - 1 / 2) ^ 2) ∧
      (∀ r : ℝ, altLeftBoundaryDrift N ((N : ℝ) / 4) r = 0 ↔ r = 1 / 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrad : 1 - 4 * ((N : ℝ) / 4) / (N : ℝ) = 0 := by field_simp [hN_ne]; ring
  have hm : altLeftEquilibriumMinus N ((N : ℝ) / 4) = 1 / 2 := by
    rw [altLeftEquilibriumMinus_apply, hrad, Real.sqrt_zero]; ring
  have hp : altLeftEquilibriumPlus N ((N : ℝ) / 4) = 1 / 2 := by
    rw [altLeftEquilibriumPlus_apply, hrad, Real.sqrt_zero]; ring
  refine ⟨hm, hp, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [altLeftBoundaryDrift_factorization hN le_rfl r, hm, hp]; ring
  · rw [altLeftBoundaryDrift_eq_zero_iff hN le_rfl r, hm, hp, or_self]

/-- Canonical subcritical (left-opening) saddle-node bifurcation of the left-boundary equilibrium
equation $\alpha - N\bar{\rho}_0(1 - \bar{\rho}_0) = 0$ at $(\alpha, \bar{\rho}_0) = (N/4, 1/2)$,
instantiating `Bifurcation.exists_saddleNode_subcritical`. -/
theorem altLeftBoundary_subcritical_saddleNode {N : ℕ} (hN : 1 ≤ N) :
    let f : ℝ × ℝ → ℝ := fun p ↦ altLeftBoundaryDrift N p.1 p.2
    let μ₀ : ℝ := (N : ℝ) / 4
    let x₀ : ℝ := 1 / 2
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ 2 μCurve (Ioo (x₀ - ε) (x₀ + ε)) ∧ μCurve x₀ = μ₀ ∧
        deriv μCurve x₀ = 0 ∧ deriv (deriv μCurve) x₀ < 0 ∧
        (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), x ≠ x₀ → μCurve x < μ₀) ∧
        (∀ μ ∈ Ioo μ₀ (μ₀ + η), ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), f (μ, x) ≠ 0) ∧
        {x ∈ Ioo (x₀ - ε) (x₀ + ε) | f (μ₀, x) = 0} = {x₀} ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo (μ₀ - η₀) μ₀,
          ∃ x₁ ∈ Ioo (x₀ - ε) x₀, ∃ x₂ ∈ Ioo x₀ (x₀ + ε),
            {x ∈ Ioo (x₀ - ε) (x₀ + ε) | f (μ, x) = 0} = {x₁, x₂}) ∧
        (∀ x₁ ∈ Ioo (x₀ - ε) x₀, ∀ x₂ ∈ Ioo x₀ (x₀ + ε),
          deriv (fun y ↦ f (μCurve x₁, y)) x₁ * deriv (fun y ↦ f (μCurve x₂, y)) x₂ < 0) := by
  intro f μ₀ x₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hf_eq : f = fun p : ℝ × ℝ ↦ p.1 - (N : ℝ) * (p.2 * (1 - p.2)) :=
    funext fun p ↦ by dsimp [f]; rw [altLeftBoundaryDrift_apply, tasepFlux_def]
  have hf_smooth : ContDiffOn ℝ (2 : ℕ∞) f univ := by
    rw [hf_eq]
    exact (contDiff_fst.sub
      (contDiff_const.mul (contDiff_snd.mul (contDiff_const.sub contDiff_snd)))).contDiffOn
  have hf0 : f (μ₀, x₀) = 0 := by
    dsimp [f, μ₀, x₀]; rw [altLeftBoundaryDrift_apply, tasepFlux_half]; ring
  have hdx_fun : ∀ μ : ℝ, deriv (fun x ↦ f (μ, x)) = fun x ↦ (N : ℝ) * (2 * x - 1) :=
    fun μ ↦ funext fun x ↦ (hasDerivAt_altLeftBoundaryDrift N μ x).deriv
  have hx0 : deriv (fun x ↦ f (μ₀, x)) x₀ = 0 := by
    rw [hdx_fun μ₀]; dsimp [x₀]; ring
  have hdμ : deriv (fun μ ↦ f (μ, x₀)) μ₀ = 1 := by
    have hlin : (fun μ ↦ f (μ, x₀)) = fun μ ↦ μ - (N : ℝ) * tasepFlux x₀ :=
      funext fun μ ↦ altLeftBoundaryDrift_apply N μ x₀
    rw [hlin]
    exact ((hasDerivAt_id μ₀).sub_const _).deriv
  have hdxx : deriv (deriv (fun x ↦ f (μ₀, x))) x₀ = 2 * (N : ℝ) := by
    rw [hdx_fun μ₀]
    have hd2 : HasDerivAt (fun x ↦ (N : ℝ) * (2 * x - 1)) ((N : ℝ) * (2 * 1 - 0)) x₀ :=
      (((hasDerivAt_id x₀).const_mul 2).sub (hasDerivAt_const x₀ 1)).const_mul (N : ℝ)
    rw [hd2.deriv]; ring
  obtain ⟨ε, hε, η, hη, -, μCurve, hrest⟩ :=
    Bifurcation.exists_saddleNode_subcritical isOpen_univ (mem_univ (μ₀, x₀)) le_rfl hf_smooth hf0
      hx0 (by rw [hdμ]; norm_num) (by rw [hdxx, hdμ]; linarith)
  exact ⟨ε, hε, η, hη, μCurve, hrest⟩

/-- Universal excess-production lower bound $\alpha - N/4 \le \alpha - N r(1 - r)$ for all
$r \in \mathbb{R}$. -/
theorem altLeftBoundaryDrift_ge_excess (N : ℕ) (α r : ℝ) :
    α - (N : ℝ) / 4 ≤ altLeftBoundaryDrift N α r := by
  rw [altLeftBoundaryDrift_apply]
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hflux : tasepFlux r ≤ 1 / 4 := tasepFlux_le_quarter r
  nlinarith

/-- Above the critical capacity ($\alpha > N / 4$), the left-boundary drift is strictly positive
and has no equilibrium roots anywhere on $\mathbb{R}$. -/
theorem altLeftBoundaryDrift_pos_of_supercritical {N : ℕ} {α : ℝ}
    (hα : (N : ℝ) / 4 < α) (r : ℝ) :
    0 < altLeftBoundaryDrift N α r ∧ altLeftBoundaryDrift N α r ≠ 0 := by
  have hpos : 0 < altLeftBoundaryDrift N α r := by
    linarith [altLeftBoundaryDrift_ge_excess N α r]
  exact ⟨hpos, ne_of_gt hpos⟩

/-- Unbounded off-track reservoir growth above capacity: when $\alpha > N / 4$ and
$\varepsilon > 0$, any boundary trajectories $\rho_0, \bar{\rho} : \mathbb{R} \to \mathbb{R}$ with
bounded on-track density $\bar{\rho}(\tau) \le 1$ and boundary mass balance
$\varepsilon \partial_\tau (\rho_0 + N\bar{\rho}) = \alpha - N\bar{\rho}(1 - \bar{\rho})$ satisfy
$\rho_0(\tau) \to +\infty$ as $\tau \to +\infty$. -/
theorem tendsto_offTrackReservoir_atTop_of_supercritical {N : ℕ} {α ε : ℝ}
    (hα : (N : ℝ) / 4 < α) (hε : 0 < ε) {ρ₀ ρbar : ℝ → ℝ}
    (hρbar : ∀ τ : ℝ, ρbar τ ≤ 1)
    (hdiff : ∀ τ : ℝ, DifferentiableAt ℝ (fun s ↦ ρ₀ s + (N : ℝ) * ρbar s) τ)
    (hbal : ∀ τ : ℝ,
      ε * deriv (fun s ↦ ρ₀ s + (N : ℝ) * ρbar s) τ = altLeftBoundaryDrift N α (ρbar τ)) :
    Tendsto ρ₀ atTop atTop := by
  set g : ℝ → ℝ := fun s ↦ ρ₀ s + (N : ℝ) * ρbar s
  set c : ℝ := (α - (N : ℝ) / 4) / ε
  have hc_pos : 0 < c := div_pos (by linarith) hε
  have hg_deriv : ∀ τ : ℝ, c ≤ deriv g τ := fun τ ↦ by
    rw [div_le_iff₀ hε, mul_comm, hbal τ]
    exact altLeftBoundaryDrift_ge_excess N α (ρbar τ)
  have hlin_tendsto : Tendsto (fun τ : ℝ ↦ (g 0 - (N : ℝ)) + c * τ) atTop atTop :=
    tendsto_atTop_add_const_left atTop (g 0 - (N : ℝ)) (tendsto_id.const_mul_atTop hc_pos)
  refine tendsto_atTop_mono' atTop ?_ hlin_tendsto
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  have hmvt : c * (τ - 0) ≤ g τ - g 0 :=
    mul_sub_le_image_sub_of_le_deriv hdiff hg_deriv hτ
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have htrack_le : (N : ℝ) * ρbar τ ≤ (N : ℝ) := by nlinarith [hρbar τ]
  dsimp [g] at hmvt ⊢
  linarith

end LeftBoundarySaddleNode

section WaveAndShockVelocities

/-- Characteristic wave velocity
$v_g(\bar{\rho}) = \frac{1 - 2\bar{\rho}}{1 + (\Omega_D / (N\Omega_A)) / (1 - \bar{\rho})^2}$
of the reduced $N$-track conservation law. -/
noncomputable def multiTrackWaveVelocity (N : ℕ) (ΩA ΩD ρbar : ℝ) : ℝ :=
  (1 - 2 * ρbar) / (1 + (ΩD / ((N : ℝ) * ΩA)) / (1 - ρbar) ^ 2)

lemma multiTrackWaveVelocity_def (N : ℕ) (ΩA ΩD ρbar : ℝ) :
    multiTrackWaveVelocity N ΩA ΩD ρbar =
      (1 - 2 * ρbar) / (1 + (ΩD / ((N : ℝ) * ΩA)) / (1 - ρbar) ^ 2) := by rfl

@[simp, grind =]
lemma multiTrackWaveVelocity_apply (N : ℕ) (ΩA ΩD ρbar : ℝ) :
    multiTrackWaveVelocity N ΩA ΩD ρbar =
      (1 - 2 * ρbar) / (1 + (ΩD / ((N : ℝ) * ΩA)) / (1 - ρbar) ^ 2) := by rfl

/-- Rankine–Hugoniot shock velocity
$v_s(\bar{\rho}_L, \bar{\rho}_R) =
\frac{1 - \bar{\rho}_L - \bar{\rho}_R}{1 +
(\Omega_D / (N\Omega_A)) / ((1 - \bar{\rho}_L)(1 - \bar{\rho}_R))}$
for the reduced $N$-track conservation law. -/
noncomputable def multiTrackShockVelocity (N : ℕ) (ΩA ΩD ρbarL ρbarR : ℝ) : ℝ :=
  (1 - ρbarL - ρbarR) / (1 + (ΩD / ((N : ℝ) * ΩA)) / ((1 - ρbarL) * (1 - ρbarR)))

lemma multiTrackShockVelocity_def (N : ℕ) (ΩA ΩD ρbarL ρbarR : ℝ) :
    multiTrackShockVelocity N ΩA ΩD ρbarL ρbarR =
      (1 - ρbarL - ρbarR) / (1 + (ΩD / ((N : ℝ) * ΩA)) / ((1 - ρbarL) * (1 - ρbarR))) := by rfl

@[simp, grind =]
lemma multiTrackShockVelocity_apply (N : ℕ) (ΩA ΩD ρbarL ρbarR : ℝ) :
    multiTrackShockVelocity N ΩA ΩD ρbarL ρbarR =
      (1 - ρbarL - ρbarR) / (1 + (ΩD / ((N : ℝ) * ΩA)) / ((1 - ρbarL) * (1 - ρbarR))) := by rfl

/-- Diagonal consistency: as left and right densities coalesce ($\bar{\rho}_L = \bar{\rho}_R$),
the shock velocity formula reduces identically to the characteristic wave velocity. -/
theorem multiTrackShockVelocity_self (N : ℕ) (ΩA ΩD ρbar : ℝ) :
    multiTrackShockVelocity N ΩA ΩD ρbar ρbar = multiTrackWaveVelocity N ΩA ΩD ρbar := by
  rw [multiTrackShockVelocity_apply, multiTrackWaveVelocity_apply]
  congr 1 <;> ring

/-- Exact derivation of the characteristic wave velocity $v_g$ as the derivative $\Phi'(\rho)$ of
the leading-order isotropic flux `isotropicFlux` evaluated at $\rho = f_a(\bar{\rho})$. -/
theorem deriv_isotropicFlux_totalDensityFromOnTrack {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD ρbar : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hρbar : ρbar ∈ Ico 0 1) :
    deriv (isotropicFlux N ΩA ΩD) (totalDensityFromOnTrack N ΩA ΩD ρbar) =
      multiTrackWaveVelocity N ΩA ΩD ρbar := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ρ : ℝ := totalDensityFromOnTrack N ΩA ΩD ρbar
  have hρ_nn : 0 ≤ ρ := by
    dsimp [ρ]; rw [totalDensityFromOnTrack_def]
    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hfrac : 0 ≤ ΩD * ρbar / (ΩA * (1 - ρbar)) :=
      div_nonneg (mul_nonneg hΩD.le hρbar.1) (mul_nonneg hΩA.le (by linarith [hρbar.2]))
    nlinarith [hρbar.1]
  have hinv_pt : onTrackFromTotal N ΩA ΩD ρ = ρbar :=
    onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD hρbar
  have hinv := hasDerivAt_onTrackFromTotal hN hΩA hΩD hρ_nn
  rw [hinv_pt] at hinv
  have htasep : HasDerivAt tasepFlux (1 - 2 * ρbar) ρbar := by
    rw [show tasepFlux = fun u ↦ u * (1 - u) from funext tasepFlux_def]
    have hd1 : HasDerivAt (fun u ↦ 1 - u) (0 - 1) ρbar :=
      (hasDerivAt_const ρbar (1 : ℝ)).sub (hasDerivAt_id ρbar)
    have hmul : HasDerivAt (fun u ↦ u * (1 - u)) (1 * (1 - ρbar) + ρbar * (0 - 1)) ρbar :=
      (hasDerivAt_id ρbar).mul hd1
    rwa [show (1 : ℝ) * (1 - ρbar) + ρbar * (0 - 1) = 1 - 2 * ρbar by ring] at hmul
  have htasep_at : HasDerivAt tasepFlux (1 - 2 * ρbar) (onTrackFromTotal N ΩA ΩD ρ) := by
    rwa [hinv_pt]
  have hflux_eq : isotropicFlux N ΩA ΩD =
      fun r ↦ (N : ℝ) * tasepFlux (onTrackFromTotal N ΩA ΩD r) :=
    funext (isotropicFlux_def N ΩA ΩD)
  have hcomp : HasDerivAt (isotropicFlux N ΩA ΩD)
      ((N : ℝ) * ((1 - 2 * ρbar) * ((N : ℝ) * adiabaticTimescaleCoeff N ΩA ΩD ρbar)⁻¹)) ρ := by
    rw [hflux_eq]
    exact (HasDerivAt.comp ρ htasep_at hinv).const_mul (N : ℝ)
  rw [hcomp.deriv, adiabaticTimescaleCoeff_def, multiTrackWaveVelocity_def]
  set C : ℝ := 1 + ΩD / ((N : ℝ) * ΩA) / (1 - ρbar) ^ 2
  calc (N : ℝ) * ((1 - 2 * ρbar) * ((N : ℝ) * C)⁻¹)
    _ = ((N : ℝ) * (1 - 2 * ρbar)) / ((N : ℝ) * C) := by ring
    _ = (1 - 2 * ρbar) / C := mul_div_mul_left (1 - 2 * ρbar) C hN_ne

/-- Exact derivation of the multi-track shock velocity $v_s$ from the canonical Rankine–Hugoniot
jump condition `TauCeti.PDE.rankineHugoniotSpeed` applied to `isotropicFlux`. -/
theorem rankineHugoniotSpeed_isotropicFlux_eq_shockVelocity {N : ℕ} (hN : 1 ≤ N)
    {ΩA ΩD ρbarL ρbarR : ℝ} (hΩA : 0 < ΩA) (hΩD : 0 < ΩD)
    (hL : ρbarL ∈ Ico 0 1) (hR : ρbarR ∈ Ico 0 1) (hne : ρbarL ≠ ρbarR) :
    TauCeti.PDE.rankineHugoniotSpeed (isotropicFlux N ΩA ΩD)
        (totalDensityFromOnTrack N ΩA ΩD ρbarL) (totalDensityFromOnTrack N ΩA ΩD ρbarR) =
      multiTrackShockVelocity N ΩA ΩD ρbarL ρbarR := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hΩA_ne : ΩA ≠ 0 := ne_of_gt hΩA
  have h1L : 1 - ρbarL ≠ 0 := by linarith [hL.2]
  have h1R : 1 - ρbarR ≠ 0 := by linarith [hR.2]
  have hdiff_ne : ρbarR - ρbarL ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [TauCeti.PDE.rankineHugoniotSpeed_apply, isotropicFlux_apply, isotropicFlux_apply,
    onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD hL,
    onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD hR,
    tasepFlux_def, tasepFlux_def, totalDensityFromOnTrack_def, totalDensityFromOnTrack_def,
    multiTrackShockVelocity_def]
  have hnum : (N : ℝ) * (ρbarR * (1 - ρbarR)) - (N : ℝ) * (ρbarL * (1 - ρbarL)) =
      ((N : ℝ) * (ρbarR - ρbarL)) * (1 - ρbarL - ρbarR) := by ring
  have hden : ((N : ℝ) * ρbarR + ΩD * ρbarR / (ΩA * (1 - ρbarR))) -
      ((N : ℝ) * ρbarL + ΩD * ρbarL / (ΩA * (1 - ρbarL))) =
      ((N : ℝ) * (ρbarR - ρbarL)) *
        (1 + (ΩD / ((N : ℝ) * ΩA)) / ((1 - ρbarL) * (1 - ρbarR))) := by
    field_simp [hN_ne, hΩA_ne, h1L, h1R]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hN_ne hdiff_ne)]

/-- Counter-propagating characteristic waves for $\alpha < N / 4$: the low-density wave from
$\bar{\rho}_-$ moves rightward ($v_g(\bar{\rho}_-) > 0$), while any high-density wave with
$\bar{\rho}_R \in (\bar{\rho}_+, 1)$ moves leftward ($v_g(\bar{\rho}_R) < 0$). -/
theorem multiTrackWaveVelocity_counterpropagating {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD α : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 ≤ ΩD) (hα : α < (N : ℝ) / 4) :
    0 < multiTrackWaveVelocity N ΩA ΩD (altLeftEquilibriumMinus N α) ∧
      ∀ ρbarR ∈ Ico 0 1, altLeftEquilibriumPlus N α < ρbarR →
        multiTrackWaveVelocity N ΩA ΩD ρbarR < 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨hminus, hplus⟩ := altLeftEquilibrium_lt hN hα
  refine ⟨?_, fun ρbarR hR hgt ↦ ?_⟩
  · rw [multiTrackWaveVelocity_apply]
    have h1 : 0 < 1 - altLeftEquilibriumMinus N α := by linarith
    have hden : 0 < 1 + (ΩD / ((N : ℝ) * ΩA)) / (1 - altLeftEquilibriumMinus N α) ^ 2 := by
      positivity
    exact div_pos (by linarith) hden
  · rw [multiTrackWaveVelocity_apply]
    have h1 : 0 < 1 - ρbarR := by linarith [hR.2]
    have hden : 0 < 1 + (ΩD / ((N : ℝ) * ΩA)) / (1 - ρbarR) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden

/-- Shock-driven destabilization criterion: for $\alpha < N / 4$ and $\beta > 0$, the shock
between left state $\bar{\rho}_-$ and clamped right state $\max(0, 1 - \beta)$ propagates leftward
($v_s < 0$) if and only if the right-boundary density exceeds the unstable threshold
$\bar{\rho}_+$, which holds if and only if $\beta < \bar{\rho}_-$. -/
theorem altShock_destabilizes_iff {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD α β : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 ≤ ΩD) (hα : α < (N : ℝ) / 4) (hβ : 0 < β) :
    (multiTrackShockVelocity N ΩA ΩD (altLeftEquilibriumMinus N α)
        (altRightBoundaryDensity β) < 0 ↔
      altLeftEquilibriumPlus N α < altRightBoundaryDensity β) ∧
    (altLeftEquilibriumPlus N α < altRightBoundaryDensity β ↔
      β < altLeftEquilibriumMinus N α) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨hminus, hplus⟩ := altLeftEquilibrium_lt hN hα
  have hsum := altLeftEquilibrium_sum N α
  have hR_mem := altRightBoundaryDensity_mem_Ico hβ
  have h1L : 0 < 1 - altLeftEquilibriumMinus N α := by linarith
  have h1R : 0 < 1 - altRightBoundaryDensity β := by linarith [hR_mem.2]
  have hden : 0 < 1 + (ΩD / ((N : ℝ) * ΩA)) /
      ((1 - altLeftEquilibriumMinus N α) * (1 - altRightBoundaryDensity β)) := by positivity
  refine ⟨?_, ?_⟩
  · rw [multiTrackShockVelocity_apply, div_lt_iff₀ hden, zero_mul]
    constructor <;> intro h <;> linarith
  · rw [altRightBoundaryDensity_apply, lt_max_iff]
    have hnot_neg : ¬ altLeftEquilibriumPlus N α < 0 := by linarith
    simp only [hnot_neg, false_or]
    constructor <;> intro h <;> linarith

end WaveAndShockVelocities

section PhaseDiagramAndNeurodegeneration

/-- Alternate-boundary low-density (`LD`) phase predicate: sub-capacity production
$\alpha < N / 4$ and exit rate above the shock threshold ($\bar{\rho}_- < \beta$). -/
def IsAltBoundaryLD (N : ℕ) (α β : ℝ) : Prop :=
  α < (N : ℝ) / 4 ∧ altLeftEquilibriumMinus N α < β

lemma isAltBoundaryLD_def (N : ℕ) (α β : ℝ) :
    IsAltBoundaryLD N α β = (α < (N : ℝ) / 4 ∧ altLeftEquilibriumMinus N α < β) := by rfl

@[simp, grind =]
lemma isAltBoundaryLD_iff (N : ℕ) (α β : ℝ) :
    IsAltBoundaryLD N α β ↔ α < (N : ℝ) / 4 ∧ altLeftEquilibriumMinus N α < β := by rfl

/-- Alternate-boundary congested / high-density (`C/HD`) phase predicate: left-boundary reservoir
buildup accompanied by exit-limited bulk track density $1 - \beta$ ($\beta < 1 / 2$). -/
def IsAltBoundaryCHD (N : ℕ) (α β : ℝ) : Prop :=
  (α ≤ (N : ℝ) / 4 ∧ β < altLeftEquilibriumMinus N α) ∨ ((N : ℝ) / 4 < α ∧ β < 1 / 2)

lemma isAltBoundaryCHD_def (N : ℕ) (α β : ℝ) :
    IsAltBoundaryCHD N α β =
      ((α ≤ (N : ℝ) / 4 ∧ β < altLeftEquilibriumMinus N α) ∨ ((N : ℝ) / 4 < α ∧ β < 1 / 2)) := by
  rfl

@[simp, grind =]
lemma isAltBoundaryCHD_iff (N : ℕ) (α β : ℝ) :
    IsAltBoundaryCHD N α β ↔
      (α ≤ (N : ℝ) / 4 ∧ β < altLeftEquilibriumMinus N α) ∨ ((N : ℝ) / 4 < α ∧ β < 1 / 2) := by
  rfl

/-- Alternate-boundary congested / maximal-current (`C/MC`) phase predicate: overproduction
$\alpha > N / 4$ with fast exit $\beta > 1 / 2$ and maximal-current bulk density $1 / 2$. -/
def IsAltBoundaryCMC (N : ℕ) (α β : ℝ) : Prop :=
  (N : ℝ) / 4 < α ∧ 1 / 2 < β

lemma isAltBoundaryCMC_def (N : ℕ) (α β : ℝ) :
    IsAltBoundaryCMC N α β = ((N : ℝ) / 4 < α ∧ 1 / 2 < β) := by rfl

@[simp, grind =]
lemma isAltBoundaryCMC_iff (N : ℕ) (α β : ℝ) :
    IsAltBoundaryCMC N α β ↔ (N : ℝ) / 4 < α ∧ 1 / 2 < β := by rfl

/-- Pairwise mutual disjointness of the `LD`, `C/HD`, and `C/MC` phases in $(\alpha, \beta)$
parameter space. -/
theorem altBoundary_phases_disjoint (N : ℕ) (α β : ℝ) :
    ¬ (IsAltBoundaryLD N α β ∧ IsAltBoundaryCHD N α β) ∧
      ¬ (IsAltBoundaryLD N α β ∧ IsAltBoundaryCMC N α β) ∧
      ¬ (IsAltBoundaryCHD N α β ∧ IsAltBoundaryCMC N α β) := by
  simp only [isAltBoundaryLD_iff, isAltBoundaryCHD_iff, isAltBoundaryCMC_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩ | ⟨h3, _⟩⟩ <;> linarith
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; linarith
  · rintro ⟨⟨h1, _⟩ | ⟨_, h1⟩, ⟨h2, h3⟩⟩ <;> linarith

/-- Critical production rate $\alpha_{\mathrm{crit}}(N, \beta)$ defining the boundary of the
unjammed `LD` phase: $N\beta(1 - \beta)$ for $\beta < 1 / 2$ and $N / 4$ for $\beta \ge 1 / 2$. -/
noncomputable def altCriticalProductionRate (N : ℕ) (β : ℝ) : ℝ :=
  if β < 1 / 2 then (N : ℝ) * β * (1 - β) else (N : ℝ) / 4

lemma altCriticalProductionRate_def (N : ℕ) (β : ℝ) :
    altCriticalProductionRate N β =
      if β < 1 / 2 then (N : ℝ) * β * (1 - β) else (N : ℝ) / 4 := by rfl

@[simp, grind =]
lemma altCriticalProductionRate_apply (N : ℕ) (β : ℝ) :
    altCriticalProductionRate N β =
      if β < 1 / 2 then (N : ℝ) * β * (1 - β) else (N : ℝ) / 4 := by rfl

/-- Exact characterization of the unjammed `LD` phase via the critical production threshold:
$(\alpha, \beta)$ lies in `LD` if and only if $\alpha < \alpha_{\mathrm{crit}}(N, \beta)$. -/
theorem isAltBoundaryLD_iff_lt_critical {N : ℕ} (hN : 1 ≤ N) (α β : ℝ) :
    IsAltBoundaryLD N α β ↔ α < altCriticalProductionRate N β := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [isAltBoundaryLD_iff, altCriticalProductionRate_apply]
  split_ifs with hβ
  · have hquad_lt : (N : ℝ) * β * (1 - β) < (N : ℝ) / 4 := by
      have hsq : 0 < (N : ℝ) * (1 / 2 - β) ^ 2 := mul_pos hN_pos (sq_pos_of_pos (by linarith))
      linarith [show (N : ℝ) / 4 - (N : ℝ) * β * (1 - β) = (N : ℝ) * (1 / 2 - β) ^ 2 by ring]
    have hu_pos : 0 < 1 - 2 * β := by linarith
    constructor
    · rintro ⟨hα, hcurve⟩
      rw [altLeftEquilibriumMinus_apply] at hcurve
      have hlt_sqrt : 1 - 2 * β < Real.sqrt (1 - 4 * α / (N : ℝ)) := by linarith
      have hdisc_nn : 0 ≤ 1 - 4 * α / (N : ℝ) := by
        have hlt : 4 * α / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by linarith)
        linarith
      have hsq_lt : (1 - 2 * β) ^ 2 < 1 - 4 * α / (N : ℝ) := by
        have h1 : (1 - 2 * β) ^ 2 < Real.sqrt (1 - 4 * α / (N : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hlt_sqrt hu_pos.le (by norm_num)
        rwa [Real.sq_sqrt hdisc_nn] at h1
      have hdiv_lt : 4 * α / (N : ℝ) < 4 * β * (1 - β) := by linarith
      have hmul := (div_lt_iff₀ hN_pos).mp hdiv_lt
      linarith
    · intro hα_crit
      have hα : α < (N : ℝ) / 4 := lt_trans hα_crit hquad_lt
      refine ⟨hα, ?_⟩
      rw [altLeftEquilibriumMinus_apply]
      have hdiv_lt : 4 * α / (N : ℝ) < 4 * β * (1 - β) :=
        (div_lt_iff₀ hN_pos).mpr (by linarith)
      have hsq_lt : (1 - 2 * β) ^ 2 < 1 - 4 * α / (N : ℝ) := by linarith
      have hsqrt_lt : 1 - 2 * β < Real.sqrt (1 - 4 * α / (N : ℝ)) := by
        rw [← Real.sqrt_sq hu_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      linarith
  · push Not at hβ
    exact ⟨fun h ↦ h.1, fun hα ↦ ⟨hα, lt_of_lt_of_le (altLeftEquilibrium_lt hN hα).1 hβ⟩⟩

/-- Exact characterization of the congested `C/HD` phase as the connected open region
$\{\beta < 1 / 2 \land \alpha_{\mathrm{crit}}(N, \beta) < \alpha\}$. -/
theorem isAltBoundaryCHD_iff_gt_critical {N : ℕ} (hN : 1 ≤ N) (α β : ℝ) :
    IsAltBoundaryCHD N α β ↔ β < 1 / 2 ∧ altCriticalProductionRate N β < α := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [isAltBoundaryCHD_iff, altCriticalProductionRate_apply]
  by_cases hβ : β < 1 / 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ h]
    have hquad_lt : (N : ℝ) * β * (1 - β) < (N : ℝ) / 4 := by
      have hsq : 0 < (N : ℝ) * (1 / 2 - β) ^ 2 := mul_pos hN_pos (sq_pos_of_pos (by linarith))
      linarith [show (N : ℝ) / 4 - (N : ℝ) * β * (1 - β) = (N : ℝ) * (1 / 2 - β) ^ 2 by ring]
    have hu_pos : 0 < 1 - 2 * β := by linarith
    constructor
    · rintro (⟨hα_le, hcurve⟩ | ⟨hα_gt, _⟩)
      · refine ⟨hβ, ?_⟩
        rw [altLeftEquilibriumMinus_apply] at hcurve
        have hsqrt_lt : Real.sqrt (1 - 4 * α / (N : ℝ)) < 1 - 2 * β := by linarith
        have hdisc_nn : 0 ≤ 1 - 4 * α / (N : ℝ) := by
          have hle : 4 * α / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith)
          linarith
        have hsq_lt : 1 - 4 * α / (N : ℝ) < (1 - 2 * β) ^ 2 := by
          have h1 : Real.sqrt (1 - 4 * α / (N : ℝ)) ^ 2 < (1 - 2 * β) ^ 2 :=
            pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
          rwa [Real.sq_sqrt hdisc_nn] at h1
        have hdiv_gt : 4 * β * (1 - β) < 4 * α / (N : ℝ) := by linarith
        have hmul := (lt_div_iff₀ hN_pos).mp hdiv_gt
        linarith
      · exact ⟨hβ, lt_trans hquad_lt hα_gt⟩
    · rintro ⟨_, hα_crit⟩
      rcases le_or_gt α ((N : ℝ) / 4) with hα_le | hα_gt
      · left
        refine ⟨hα_le, ?_⟩
        rw [altLeftEquilibriumMinus_apply]
        have hdisc_nn : 0 ≤ 1 - 4 * α / (N : ℝ) := by
          have hle : 4 * α / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith)
          linarith
        have hdiv_gt : 4 * β * (1 - β) < 4 * α / (N : ℝ) :=
          (lt_div_iff₀ hN_pos).mpr (by linarith)
        have hsq_lt : 1 - 4 * α / (N : ℝ) < (1 - 2 * β) ^ 2 := by linarith
        have hsqrt_lt : Real.sqrt (1 - 4 * α / (N : ℝ)) < 1 - 2 * β := by
          rw [← Real.sqrt_sq hu_pos.le]
          exact Real.sqrt_lt_sqrt hdisc_nn hsq_lt
        linarith
      · exact Or.inr ⟨hα_gt, hβ⟩
  · refine ⟨?_, fun h ↦ absurd h.1 hβ⟩
    rintro (⟨hα_le, hcurve⟩ | ⟨_, hβ'⟩)
    · push Not at hβ
      rw [altLeftEquilibriumMinus_apply] at hcurve
      have hnn : 0 ≤ Real.sqrt (1 - 4 * α / (N : ℝ)) := Real.sqrt_nonneg _
      linarith
    · exact absurd hβ' hβ

/-- Phase trichotomy off the critical boundary $\alpha = \alpha_{\mathrm{crit}}(N, \beta)$ and the
congested sub-phase ray $\{\alpha \ge N / 4, \beta = 1 / 2\}$. -/
theorem altBoundary_phase_trichotomy {N : ℕ} (hN : 1 ≤ N) {α β : ℝ}
    (hcrit : α ≠ altCriticalProductionRate N β)
    (hsub : (N : ℝ) / 4 ≤ α → β ≠ 1 / 2) :
    IsAltBoundaryLD N α β ∨ IsAltBoundaryCHD N α β ∨ IsAltBoundaryCMC N α β := by
  rcases lt_or_gt_of_ne hcrit with hlt | hgt
  · exact Or.inl ((isAltBoundaryLD_iff_lt_critical hN α β).mpr hlt)
  · by_cases hβ : β < 1 / 2
    · exact Or.inr (Or.inl ((isAltBoundaryCHD_iff_gt_critical hN α β).mpr ⟨hβ, hgt⟩))
    · have hcrit_eq : altCriticalProductionRate N β = (N : ℝ) / 4 := by
        rw [altCriticalProductionRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hβ]
      have hα_gt : (N : ℝ) / 4 < α := hcrit_eq ▸ hgt
      have hβ_ge : 1 / 2 ≤ β := not_lt.mp hβ
      have hβ_gt : 1 / 2 < β := lt_of_le_of_ne hβ_ge (hsub hα_gt.le).symm
      exact Or.inr (Or.inr ⟨hα_gt, hβ_gt⟩)

/-- For any $N \ge 1$ and $\beta > 0$, $\alpha_{\mathrm{crit}}(N, \beta)$ is the least upper bound
of achievable positive production fluxes $\alpha$ in the unjammed `LD` phase. -/
theorem isLUB_altBoundaryLD_flux {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) :
    IsLUB {α : ℝ | 0 < α ∧ IsAltBoundaryLD N α β} (altCriticalProductionRate N β) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set c : ℝ := altCriticalProductionRate N β
  have hc_pos : 0 < c := by
    dsimp [c]; rw [altCriticalProductionRate_apply]
    split_ifs with hlt
    · exact mul_pos (mul_pos hN_pos hβ) (by linarith)
    · positivity
  refine ⟨fun α hα ↦ ((isAltBoundaryLD_iff_lt_critical hN α β).mp hα.2).le, fun b hb ↦ ?_⟩
  by_contra! hlt
  set m : ℝ := max (c / 2) ((b + c) / 2)
  have hm_pos : 0 < m := lt_of_lt_of_le (half_pos hc_pos) (le_max_left _ _)
  have hm_lt : m < c := max_lt (half_lt_self hc_pos) (by linarith)
  have hm_le_b : m ≤ b := hb ⟨hm_pos, (isAltBoundaryLD_iff_lt_critical hN m β).mpr hm_lt⟩
  have hmid_le : (b + c) / 2 ≤ m := le_max_right _ _
  linarith

/-- Steady-state bulk flux in the `LD` phase ($\rho_b = \bar{\rho}_-$): total active-track flux
equals the source production rate $\alpha$, independent of track count $N$. -/
theorem altBoundaryLD_bulkFlux {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : α ≤ (N : ℝ) / 4) :
    (N : ℝ) * tasepFlux (altLeftEquilibriumMinus N α) = α := by
  have hzero : altLeftBoundaryDrift N α (altLeftEquilibriumMinus N α) = 0 :=
    (altLeftBoundaryDrift_eq_zero_iff hN hα _).mpr (Or.inl rfl)
  rw [altLeftBoundaryDrift_apply] at hzero
  linarith

/-- Steady-state bulk flux in the `C/HD` phase ($\beta < 1 / 2$, $\rho_b = 1 - \beta$): total
active-track flux saturates at $\alpha_{\mathrm{crit}}(N, \beta) = N\beta(1 - \beta)$. -/
theorem altBoundaryCHD_bulkFlux (N : ℕ) {β : ℝ} (hβ : β < 1 / 2) :
    (N : ℝ) * tasepFlux (altRightBoundaryDensity β) = altCriticalProductionRate N β ∧
      (N : ℝ) * tasepFlux (1 - β) = altCriticalProductionRate N β := by
  have hright : altRightBoundaryDensity β = 1 - β :=
    altRightBoundaryDensity_of_le_one (by linarith)
  have hval : (N : ℝ) * tasepFlux (1 - β) = altCriticalProductionRate N β := by
    rw [altCriticalProductionRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hβ h, tasepFlux_def]
    ring
  exact ⟨hright ▸ hval, hval⟩

/-- Steady-state bulk flux in the `C/MC` phase ($\beta \ge 1 / 2$, $\rho_b = 1 / 2$): total
active-track flux saturates at the maximal network capacity
$\alpha_{\mathrm{crit}}(N, \beta) = N / 4$. -/
theorem altBoundaryCMC_bulkFlux (N : ℕ) {β : ℝ} (hβ : 1 / 2 ≤ β) :
    (N : ℝ) * tasepFlux (1 / 2) = altCriticalProductionRate N β ∧
      altCriticalProductionRate N β = (N : ℝ) / 4 := by
  have hcrit : altCriticalProductionRate N β = (N : ℝ) / 4 := by
    rw [altCriticalProductionRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ)]
  refine ⟨?_, hcrit⟩
  rw [hcrit, tasepFlux_half]
  ring

/-- Neurodegenerative microtubule-degradation tipping point: if cellular production $\alpha$ and
consumption $\beta > 1 / 2$ lie within healthy capacity ($4\alpha < N_{\mathrm{healthy}}$) and
microtubule loss reduces track count to $N_{\mathrm{deg}} < 4\alpha$, the system transitions from
unjammed source-limited `LD` transport (flux $\alpha$) to jammed `C/MC` congestion with reduced
steady flux $N_{\mathrm{deg}} / 4 < \alpha$ and unbounded somatic reservoir accumulation. -/
theorem neurodegenerative_track_loss_jamming {N_healthy N_deg : ℕ} {α β : ℝ}
    (h_healthy : 4 * α < (N_healthy : ℝ)) (h_deg : (N_deg : ℝ) < 4 * α) (hβ : 1 / 2 < β) :
    N_deg < N_healthy ∧
      IsAltBoundaryLD N_healthy α β ∧
      (N_healthy : ℝ) * tasepFlux (altLeftEquilibriumMinus N_healthy α) = α ∧
      IsAltBoundaryCMC N_deg α β ∧
      (N_deg : ℝ) * tasepFlux (1 / 2) = (N_deg : ℝ) / 4 ∧
      (N_deg : ℝ) / 4 < α ∧
      (∀ ε > (0 : ℝ), ∀ ρ₀ ρbar : ℝ → ℝ, (∀ τ : ℝ, ρbar τ ≤ 1) →
        (∀ τ : ℝ, DifferentiableAt ℝ (fun s ↦ ρ₀ s + (N_deg : ℝ) * ρbar s) τ) →
        (∀ τ : ℝ,
          ε * deriv (fun s ↦ ρ₀ s + (N_deg : ℝ) * ρbar s) τ =
            altLeftBoundaryDrift N_deg α (ρbar τ)) →
        Tendsto ρ₀ atTop atTop) := by
  have hlt_cast : (N_deg : ℝ) < (N_healthy : ℝ) := lt_trans h_deg h_healthy
  have hlt_nat : N_deg < N_healthy := Nat.cast_lt.mp hlt_cast
  have hN_healthy : 1 ≤ N_healthy := by omega
  have hα_lt : α < (N_healthy : ℝ) / 4 := by linarith
  have hα_gt : (N_deg : ℝ) / 4 < α := by linarith
  have hld : IsAltBoundaryLD N_healthy α β :=
    (isAltBoundaryLD_iff_lt_critical hN_healthy α β).mpr
      (by rwa [(altBoundaryCMC_bulkFlux N_healthy hβ.le).2])
  refine ⟨hlt_nat, hld, altBoundaryLD_bulkFlux hN_healthy hα_lt.le,
    ⟨hα_gt, hβ⟩, by rw [tasepFlux_half]; ring, hα_gt,
    fun ε hε ρ₀ ρbar hρbar hdiff hbal ↦
      tendsto_offTrackReservoir_atTop_of_supercritical hα_gt hε hρbar hdiff hbal⟩

/-- Spatial track-heterogeneity bottleneck ($N_1 > N_2$): when an upstream axonal segment with
$N_1$ tracks feeds a downstream segment with $N_2$ tracks under $N_2 / 4 < \alpha < N_1 / 4$ and
$\beta > 1 / 2$, the upstream segment sustains steady source-limited flux $J_1 = \alpha$ strictly
exceeding the downstream segment's maximal active-track capacity $N_2 / 4$, forcing strictly
positive net particle accumulation at the $N_1 \to N_2$ junction for all downstream densities. -/
theorem spatial_heterogeneity_bottleneck_jamming {N₁ N₂ : ℕ} {α β : ℝ}
    (hα₂ : (N₂ : ℝ) / 4 < α) (hα₁ : α < (N₁ : ℝ) / 4) (hβ : 1 / 2 < β) :
    N₂ < N₁ ∧
      IsAltBoundaryLD N₁ α β ∧
      (N₁ : ℝ) * tasepFlux (altLeftEquilibriumMinus N₁ α) = α ∧
      (∀ r : ℝ, (N₂ : ℝ) * tasepFlux r ≤ (N₂ : ℝ) / 4) ∧
      (N₂ : ℝ) / 4 < (N₁ : ℝ) * tasepFlux (altLeftEquilibriumMinus N₁ α) ∧
      (∀ r : ℝ, 0 < altLeftBoundaryDrift N₂ α r) := by
  have hlt_cast : (N₂ : ℝ) < (N₁ : ℝ) := by linarith
  have hlt_nat : N₂ < N₁ := Nat.cast_lt.mp hlt_cast
  have hN₁ : 1 ≤ N₁ := by omega
  have hld : IsAltBoundaryLD N₁ α β :=
    (isAltBoundaryLD_iff_lt_critical hN₁ α β).mpr
      (by rwa [(altBoundaryCMC_bulkFlux N₁ hβ.le).2])
  have hflux₁ : (N₁ : ℝ) * tasepFlux (altLeftEquilibriumMinus N₁ α) = α :=
    altBoundaryLD_bulkFlux hN₁ hα₁.le
  have hcap₂ : ∀ r : ℝ, (N₂ : ℝ) * tasepFlux r ≤ (N₂ : ℝ) / 4 := fun r ↦ by
    have hN₂_nn : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg N₂
    nlinarith [tasepFlux_le_quarter r]
  exact ⟨hlt_nat, hld, hflux₁, hcap₂, by linarith,
    fun r ↦ (altLeftBoundaryDrift_pos_of_supercritical hα₂ r).1⟩

/-- Concrete simulation benchmark $(N, \alpha, \beta) = (4, 4 / 5, 1 / 5)$: lies in the
sub-capacity shock-destabilized `C/HD` phase ($\alpha < N / 4$ and $\beta < \bar{\rho}_-$). -/
theorem benchmark_fig3_isAltBoundaryCHD :
    IsAltBoundaryCHD 4 (4 / 5) (1 / 5) := by
  rw [isAltBoundaryCHD_iff]
  left
  refine ⟨by norm_num, ?_⟩
  rw [altLeftEquilibriumMinus_apply]
  have hrad : 1 - 4 * (4 / 5 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 5 := by norm_num
  rw [hrad]
  have hsqrt_lt : Real.sqrt (1 / 5 : ℝ) < 3 / 5 := by
    rw [show (3 / 5 : ℝ) = Real.sqrt ((3 / 5 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- For the simulation benchmark $(N, \alpha, \beta) = (4, 4 / 5, 1 / 5)$ and any rates
$\Omega_A > 0, \Omega_D \ge 0$, the shock connecting $\bar{\rho}_-$ to the right-boundary density
$4 / 5$ has strictly negative velocity and destabilizes the left boundary. -/
theorem benchmark_fig3_shock_destabilization {ΩA ΩD : ℝ} (hΩA : 0 < ΩA) (hΩD : 0 ≤ ΩD) :
    multiTrackShockVelocity 4 ΩA ΩD (altLeftEquilibriumMinus 4 (4 / 5))
      (altRightBoundaryDensity (1 / 5)) < 0 := by
  have hchd := benchmark_fig3_isAltBoundaryCHD
  rw [isAltBoundaryCHD_iff] at hchd
  rcases hchd with ⟨_, hβ_lt⟩ | ⟨hα_gt, _⟩
  · have hiff := altShock_destabilizes_iff (by decide : 1 ≤ 4) hΩA hΩD
      (by norm_num : (4 / 5 : ℝ) < (4 : ℕ) / 4) (by norm_num : (0 : ℝ) < 1 / 5)
    exact hiff.1.mpr (hiff.2.mpr hβ_lt)
  · norm_num at hα_gt

end PhaseDiagramAndNeurodegeneration

end Papers.arxiv_2610_28952
