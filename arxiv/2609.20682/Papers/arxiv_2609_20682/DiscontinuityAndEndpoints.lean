module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, In-Jee Jeong, Quoc-Hung Nguyen,
   Sangwook Tae, "Discontinuity of the Vlasov--Poisson Flow in $L_x^pL_v^\infty$",
   arXiv:2609.20682, https://arxiv.org/abs/2609.20682. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20682/README.md.
-/

public import Papers.arxiv_2609_20682.PacketConstruction
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Discontinuity of Vlasov--Poisson and Free Transport in $L_x^p L_v^\infty$, and Endpoint Bounds

Formalizes Sections 3.2 and 3.3 (`\label{sec:proofs}` and `\label{sec:consequences}`) of
Ke Chen, In-Jee Jeong, Quoc-Hung Nguyen, and Sangwook Tae, *Discontinuity of the
Vlasov--Poisson Flow in $L_x^pL_v^\infty$* (`arXiv:2609.20682`):

1. **Vanishing-time and fixed-time packet inflation sequences (Section 3.2, Remark 1,
   Theorems 1 & 2)**:
   - `diagSpacing`, `diagPacketDatum`, `norm_inflation_sequence`, and
     `trajectory_solution_map_discontinuous_at_zero`: an explicit sequence $h_n \downarrow 0$,
     $t_n = h_n$, $r_n = h_n^3$, $f_{0,n} = f_0^{h_n, r_n} \in \mathcal{D}$ with
     $0 \le f_{0,n} \le 1$, $\mathrm{supp}\, f_{0,n} \subset K_x \times B_R$,
     $\|f_{0,n}\|_{X_p} \to 0$, and $\|f_{0,n}\|_{L^1_{x,v}} \to 0$, while any associated
     classical Vlasov--Poisson solutions satisfy $\|f_n(t_n)\|_{X_p} \ge 1$.
   - `fixedTimeMax`, `fixedTimeRadius`, `fixedTimePacketDatum`, `fixed_time_inflation_sequence`,
     and `fixed_time_solution_map_discontinuous_at_zero`: uniform observation threshold $t_* > 0$
     and compact support $K_x \times B_R$ independent of $p, t, n$, with $f_{0,n}^{(t)} \to 0$
     in $X_p$ and $L^1_{x,v}$ while $\|f_n^{(t)}(t)\|_{X_p} \ge 1$ for every $n$.
2. **Free-transport discontinuity (Section 3.3, Corollary 4)**:
   - `free_transport_packet_lower_bound`, `free_transport_fixed_time_discontinuous_at_zero`, and
     `free_transport_trajectory_discontinuous_at_zero`: unconditional discontinuity at $0$ of
     $U(h)$ for every $h \in (0, 1)$ and $\mathcal{U}_T$ for every $T > 0$ in all dimensions
     $d \ge 1$ and $1 \le p < \infty$.
3. **Reversed-norm invariance, endpoint $p = \infty$, uniform $L^q$ decay, weighted velocity
   envelopes, and uniform output upper bound (Section 3.3)**:
   - `vLInftyXLpENorm`, `vLInftyXLpNorm`, `vLInftyXLpENorm_kineticStream` ($L_v^\infty L_x^p$
     preservation under free transport).
   - `endpoint_LInfty_eq_initial` ($p = \infty$ norm preservation along classical solutions).
   - `eLpNorm_rpow_le_integral_of_classicalSol` (uniform phase-space $L^q$ decay for
     $1 \le q < \infty$).
   - `japaneseBracket`, `nguyenEnvelopeZero`, `nguyenEnvelopeHolder`,
     `packetDatum_nguyenEnvelopes_le`, `packetDatum_nguyenEnvelopes_tendsto_zero` (vanishing
     of weighted velocity supremum and $C_v^\theta$ envelopes as $r / h \to 0$).
   - `packet_solution_xLpVInftyNorm_le` (uniform output upper bound
     $\|f^{h,r}(h)\|_{X_p} \le (3 + 2r + 2(R + 1)h)^{d/p}$).

## Main declarations

* `Papers.arxiv_2609_20682.diagSpacing`,
  `Papers.arxiv_2609_20682.diagPacketDatum`,
  `Papers.arxiv_2609_20682.norm_inflation_sequence`,
  `Papers.arxiv_2609_20682.trajectory_solution_map_discontinuous_at_zero`
* `Papers.arxiv_2609_20682.fixedTimeMax`,
  `Papers.arxiv_2609_20682.fixedTimeRadius`,
  `Papers.arxiv_2609_20682.fixedTimePacketDatum`,
  `Papers.arxiv_2609_20682.fixed_time_inflation_sequence`,
  `Papers.arxiv_2609_20682.fixed_time_solution_map_discontinuous_at_zero`
* `Papers.arxiv_2609_20682.free_transport_packet_lower_bound`,
  `Papers.arxiv_2609_20682.free_transport_fixed_time_discontinuous_at_zero`,
  `Papers.arxiv_2609_20682.free_transport_trajectory_discontinuous_at_zero`
* `Papers.arxiv_2609_20682.vLInftyXLpENorm`,
  `Papers.arxiv_2609_20682.vLInftyXLpENorm_kineticStream`,
  `Papers.arxiv_2609_20682.endpoint_LInfty_eq_initial`,
  `Papers.arxiv_2609_20682.eLpNorm_rpow_le_integral_of_classicalSol`,
  `Papers.arxiv_2609_20682.japaneseBracket`,
  `Papers.arxiv_2609_20682.nguyenEnvelopeZero`,
  `Papers.arxiv_2609_20682.nguyenEnvelopeHolder`,
  `Papers.arxiv_2609_20682.packetDatum_nguyenEnvelopes_tendsto_zero`,
  `Papers.arxiv_2609_20682.packet_solution_xLpVInftyNorm_le`

## Source correspondence

Corresponds to `vp_norm_inflation_0918.tex`
(Section 1 Remark 1, Section 3.2, and Section 3.3):

* `\label{thm:norm-inflation}` (`\eqref{eq:theorem-data}`--`\eqref{eq:diagonal-choice}`):
  `diagSpacing`, `diagPacketDatum`, `norm_inflation_sequence`,
  `trajectory_solution_map_discontinuous_at_zero`
* `\label{thm:fixed-time}` (`\eqref{eq:fixed-data}`, `\eqref{eq:fixed-conclusion}`):
  `fixedTimeMax`, `fixedTimeRadius`, `fixedTimePacketDatum`,
  `fixed_time_inflation_sequence`, `fixed_time_solution_map_discontinuous_at_zero`
* `\label{cor:free-transport}`: `free_transport_packet_lower_bound`,
  `free_transport_fixed_time_discontinuous_at_zero`,
  `free_transport_trajectory_discontinuous_at_zero`
* Section 3.3 endpoint, reversed-norm, $L^q$, weighted-envelope, and uniform upper-bound
  results: `vLInftyXLpENorm_kineticStream`, `endpoint_LInfty_eq_initial`,
  `eLpNorm_rpow_le_integral_of_classicalSol`, `packetDatum_nguyenEnvelopes_tendsto_zero`,
  `packet_solution_xLpVInftyNorm_le`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_20682

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal BigOperators

/-! ### 1. Vanishing-Time and Fixed-Time Inflation Sequences -/

section InflationSequences

/-- Diagonal spacing sequence $h_n \downarrow 0$ with $h_n < h_*$ and
$h_n^3 < \min\{h_n / 4, r_*\}$ (`\eqref{eq:diagonal-choice}`). -/
def diagSpacing (d : ℕ) (n : ℕ) : ℝ :=
  let h_star := packetMaxSpacing d (stdVelocityRadius d) (stdVelocityCutoff d)
  let r_star := packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d)
  min (h_star / 2) (min (1 / 4) (r_star ^ ((1 : ℝ) / 3) / 2)) / ((n : ℝ) + 1)

/-- Diagonal packet sequence $f_{0,n} = f_0^{h_n, h_n^3} \in \mathcal{D}$ for Theorem 1. -/
def diagPacketDatum (d : ℕ) (n : ℕ) : PhaseSpace d → ℝ :=
  packetDatum d (stdSpatialCutoff d) (stdVelocityCutoff d) (diagSpacing d n) (diagSpacing d n ^ 3)

private lemma diagSpacing_num_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < min (packetMaxSpacing d (stdVelocityRadius d) (stdVelocityCutoff d) / 2)
      (min (1 / 4)
        (packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) ^ ((1 : ℝ) / 3) / 2)) := by
  have hh := packetMaxSpacing_pos (d := d) (stdVelocityRadius_pos d) (stdVelocityCutoff d)
  have hr := packetMaxRadius_pos hd (stdVelocityRadius_pos d) (stdVelocityCutoff d)
  have hr3 : 0 < packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hr _
  positivity

theorem diagSpacing_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : 0 < diagSpacing d n :=
  div_pos (diagSpacing_num_pos hd) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem diagSpacing_le_quarter {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : diagSpacing d n ≤ 1 / 4 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (div_le_self (diagSpacing_num_pos hd).le hn1).trans
    ((min_le_right _ _).trans (min_le_left _ _))

theorem diagSpacing_lt_maxSpacing {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    diagSpacing d n < packetMaxSpacing d (stdVelocityRadius d) (stdVelocityCutoff d) := by
  have hh := packetMaxSpacing_pos (d := d) (stdVelocityRadius_pos d) (stdVelocityCutoff d)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    diagSpacing d n
      ≤ min (packetMaxSpacing d (stdVelocityRadius d) (stdVelocityCutoff d) / 2)
          (min (1 / 4)
            (packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) ^ ((1 : ℝ) / 3) / 2)) :=
        div_le_self (diagSpacing_num_pos hd).le hn1
    _ ≤ packetMaxSpacing d (stdVelocityRadius d) (stdVelocityCutoff d) / 2 := min_le_left _ _
    _ < packetMaxSpacing d (stdVelocityRadius d) (stdVelocityCutoff d) := by linarith

theorem diagSpacing_cube_lt_quarter {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    diagSpacing d n ^ 3 < diagSpacing d n / 4 := by
  have hpos := diagSpacing_pos hd n
  have hle := diagSpacing_le_quarter hd n
  nlinarith [sq_nonneg (diagSpacing d n)]

theorem diagSpacing_cube_lt_maxRadius {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    diagSpacing d n ^ 3 < packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) := by
  have hpos := diagSpacing_pos hd n
  have hr := packetMaxRadius_pos hd (stdVelocityRadius_pos d) (stdVelocityCutoff d)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle_r : diagSpacing d n ≤
      packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) ^ ((1 : ℝ) / 3) / 2 :=
    (div_le_self (diagSpacing_num_pos hd).le hn1).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  calc
    diagSpacing d n ^ 3
      ≤ (packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) ^ ((1 : ℝ) / 3) / 2) ^ 3 :=
        pow_le_pow_left₀ hpos.le hle_r 3
    _ = ((packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) ^ ((1 : ℝ) / 3)) ^
          (3 : ℝ)) / 8 := by
        rw [div_pow]
        norm_num
    _ = packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) / 8 := by
        rw [← Real.rpow_mul hr.le]
        norm_num
    _ < packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) := by linarith

theorem tendsto_diagSpacing (d : ℕ) : Tendsto (diagSpacing d) atTop (𝓝 0) := by
  unfold diagSpacing
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Vanishing-time norm inflation sequence (`\label{thm:norm-inflation}`, Remark 1,
equations `\eqref{eq:theorem-data}` and `\eqref{eq:theorem-inflation}`)**:
for every dimension $d \ge 1$, sign parameter $|\sigma| \le 1$, and $1 \le p < \infty$, the
diagonal packet family $f_{0,n} = f_0^{h_n, h_n^3}$ satisfies $f_{0,n} \in \mathcal{D}$,
$0 \le f_{0,n} \le 1$, $\mathrm{supp}\, f_{0,n} \subset K_x \times B_R$,
$\|f_{0,n}\|_{X_p} \to 0$, and $\|f_{0,n}\|_{L^1_{x,v}} \to 0$, while every associated classical
Vlasov--Poisson solution $f_n$ satisfies $\|f_n(t_n)\|_{X_p} \ge 1$ at $t_n = h_n \downarrow 0$. -/
theorem norm_inflation_sequence {d : ℕ} (hd : 1 ≤ d) {σ p : ℝ} (hσ : |σ| ≤ 1) (hp : 1 ≤ p) :
    (Tendsto (diagSpacing d) atTop (𝓝 0) ∧ ∀ n, 0 < diagSpacing d n) ∧
    (∀ n, IsAdmissibleDatum (diagPacketDatum d n)) ∧
    (∀ n z, 0 ≤ diagPacketDatum d n z ∧ diagPacketDatum d n z ≤ 1) ∧
    (∀ n x v, diagPacketDatum d n (x, v) ≠ 0 →
      x ∈ commonSpatialBox d ∧ ‖v‖ < stdVelocityRadius d) ∧
    Tendsto (fun n ↦ xLpVInftyNorm p (diagPacketDatum d n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ z : PhaseSpace d, diagPacketDatum d n z) atTop (𝓝 0) ∧
    (∀ n (f : ℝ → PhaseSpace d → ℝ),
      IsVlasovPoissonClassicalSol d σ (diagPacketDatum d n) f →
      1 ≤ xLpVInftyNorm p (f (diagSpacing d n))) := by
  have hp0 : 0 < p := by linarith
  have hadm : ∀ n, IsAdmissibleDatum (diagPacketDatum d n) ∧
      (∀ z, 0 ≤ diagPacketDatum d n z ∧ diagPacketDatum d n z ≤ 1) ∧
      (∀ x v, diagPacketDatum d n (x, v) ≠ 0 →
        x ∈ commonSpatialBox d ∧ ‖v‖ < stdVelocityRadius d) := by
    intro n
    have hh0 := diagSpacing_pos hd n
    have hh1 : diagSpacing d n ≤ 1 := (diagSpacing_le_quarter hd n).trans (by norm_num)
    have hr0 : 0 < diagSpacing d n ^ 3 := pow_pos hh0 3
    have hrh := diagSpacing_cube_lt_quarter hd n
    exact isAdmissibleDatum_packetDatum (isSpatialCutoff_stdSpatialCutoff d)
      (isVelocityCutoff_stdVelocityCutoff d) hh0 hh1 hr0 hrh
  have hXp_lim : Tendsto (fun n ↦ xLpVInftyNorm p (diagPacketDatum d n)) atTop (𝓝 0) := by
    have h_upper : Tendsto
        (fun n ↦ packetXpConst d ^ (1 / p) * (diagSpacing d n ^ 2) ^ ((d : ℝ) / p))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ diagSpacing d n ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_diagSpacing d).pow 2
      have hrpow : Tendsto (fun n ↦ (diagSpacing d n ^ 2) ^ ((d : ℝ) / p)) atTop (𝓝 0) := by
        simpa [Real.zero_rpow (by positivity : ((d : ℝ) / p) ≠ 0)] using
          hsq.rpow_const (Or.inr (by positivity : 0 ≤ (d : ℝ) / p))
      simpa using hrpow.const_mul (packetXpConst d ^ (1 / p))
    refine squeeze_zero (fun n ↦ xLpVInftyNorm_nonneg p _) (fun n ↦ ?_) h_upper
    have hh0 := diagSpacing_pos hd n
    have hh1 : diagSpacing d n < 1 := (diagSpacing_le_quarter hd n).trans_lt (by norm_num)
    have hr0 : 0 < diagSpacing d n ^ 3 := pow_pos hh0 3
    have hrh := diagSpacing_cube_lt_quarter hd n
    have hle := packetDatum_xLpVInftyNorm_le hp (isSpatialCutoff_stdSpatialCutoff d)
      (isVelocityCutoff_stdVelocityCutoff d) hh0 hh1 hr0 hrh
    have hdiv : diagSpacing d n ^ 3 / diagSpacing d n = diagSpacing d n ^ 2 := by
      field_simp [hh0.ne']
    simpa [diagPacketDatum, hdiv] using hle
  have hL1_lim : Tendsto (fun n ↦ ∫ z : PhaseSpace d, diagPacketDatum d n z) atTop (𝓝 0) := by
    have h_upper : Tendsto
        (fun n ↦ packetMassConst d (stdVelocityCutoff d) * (diagSpacing d n ^ 2) ^ d)
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ diagSpacing d n ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_diagSpacing d).pow 2
      have hpow : Tendsto (fun n ↦ (diagSpacing d n ^ 2) ^ d) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : d ≠ 0)] using hsq.pow d
      simpa using hpow.const_mul (packetMassConst d (stdVelocityCutoff d))
    refine squeeze_zero (fun n ↦ integral_nonneg fun z ↦ (hadm n).2.1 z |>.1) (fun n ↦ ?_) h_upper
    have hh0 := diagSpacing_pos hd n
    have hh1 : diagSpacing d n < 1 := (diagSpacing_le_quarter hd n).trans_lt (by norm_num)
    have hr0 : 0 < diagSpacing d n ^ 3 := pow_pos hh0 3
    have hrh := diagSpacing_cube_lt_quarter hd n
    have hle := packetDatum_integral_le (isSpatialCutoff_stdSpatialCutoff d)
      (isVelocityCutoff_stdVelocityCutoff d) hh0 hh1 hr0 hrh
    have hdiv : diagSpacing d n ^ 3 / diagSpacing d n = diagSpacing d n ^ 2 := by
      field_simp [hh0.ne']
    simpa [diagPacketDatum, hdiv] using hle
  refine ⟨⟨tendsto_diagSpacing d, diagSpacing_pos hd⟩,
    fun n ↦ (hadm n).1, fun n ↦ (hadm n).2.1, fun n ↦ (hadm n).2.2,
    hXp_lim, hL1_lim, fun n f hf ↦ ?_⟩
  have hh0 := diagSpacing_pos hd n
  have hr0 : 0 < diagSpacing d n ^ 3 := pow_pos hh0 3
  exact (packet_solution_inflation hd hσ (isSpatialCutoff_stdSpatialCutoff d)
    (isVelocityCutoff_stdVelocityCutoff d) hh0 (diagSpacing_lt_maxSpacing hd n)
    hr0 (lt_min (diagSpacing_cube_lt_quarter hd n) (diagSpacing_cube_lt_maxRadius hd n)) hf).2
    p hp

/-- **Discontinuity of the trajectory solution map**:
for every $d \ge 1$, $|\sigma| \le 1$, $1 \le p < \infty$, and $T > 0$, no trajectory solution
operator $\mathcal{S}_T$ sending admissible initial data to classical Vlasov--Poisson solutions
on $[0, T]$ (with $\mathcal{S}_T(0) = 0$) can be continuous at zero in $X_p$ or in
$X_p \cap L^1_{x,v}$. -/
theorem trajectory_solution_map_discontinuous_at_zero {d : ℕ} (hd : 1 ≤ d) {σ p T : ℝ}
    (hσ : |σ| ≤ 1) (hp : 1 ≤ p) (hT : 0 < T)
    (S_traj : (PhaseSpace d → ℝ) → ℝ → PhaseSpace d → ℝ)
    (hS_sol : ∀ g, IsAdmissibleDatum g → IsVlasovPoissonClassicalSol d σ g (S_traj g)) :
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ g, IsAdmissibleDatum g →
      xLpVInftyNorm p g + ∫ z : PhaseSpace d, g z < δ →
      ∀ s ∈ Set.Icc 0 T, xLpVInftyNorm p (S_traj g s) < ε) := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (1 / 2) (by norm_num)
  obtain ⟨⟨ht_lim, ht_pos⟩, hadm, _, _, hXp_lim, hL1_lim, hinf⟩ :=
    norm_inflation_sequence hd hσ hp
  have hsum_lim :
      Tendsto (fun n ↦ xLpVInftyNorm p (diagPacketDatum d n) +
        ∫ z : PhaseSpace d, diagPacketDatum d n z) atTop (𝓝 0) := by
    simpa using hXp_lim.add hL1_lim
  have hev_small : ∀ᶠ n in atTop,
      xLpVInftyNorm p (diagPacketDatum d n) + ∫ z : PhaseSpace d, diagPacketDatum d n z < δ :=
    (tendsto_order.mp hsum_lim).2 δ hδ_pos
  have hev_time : ∀ᶠ n in atTop, diagSpacing d n < T :=
    (tendsto_order.mp ht_lim).2 T hT
  obtain ⟨n, hn_small, hn_time⟩ := (hev_small.and hev_time).exists
  have hlt := hδ (diagPacketDatum d n) (hadm n) hn_small (diagSpacing d n)
    ⟨(ht_pos n).le, hn_time.le⟩
  have hge := hinf n (S_traj (diagPacketDatum d n)) (hS_sol _ (hadm n))
  linarith

/-- Uniform observation time threshold $t_*(d) > 0$ in Theorem 2,
independent of $p$, $t$, and $n$. -/
def fixedTimeMax (d : ℕ) : ℝ :=
  packetMaxSpacing d (stdVelocityRadius d) (stdVelocityCutoff d)

theorem fixedTimeMax_pos (d : ℕ) : 0 < fixedTimeMax d :=
  packetMaxSpacing_pos (d := d) (stdVelocityRadius_pos d) (stdVelocityCutoff d)

/-- Fixed-time radius sequence $r_n \downarrow 0$ with $r_n < \min\{t / 4, r_*\}$ for Theorem 2. -/
def fixedTimeRadius (d : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  min (t / 8) (packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) / 2) / ((n : ℝ) + 1)

/-- Fixed-time packet sequence $f_{0,n}^{(t)} = f_0^{t, r_n} \in \mathcal{D}$ for Theorem 2. -/
def fixedTimePacketDatum (d : ℕ) (t : ℝ) (n : ℕ) : PhaseSpace d → ℝ :=
  packetDatum d (stdSpatialCutoff d) (stdVelocityCutoff d) t (fixedTimeRadius d t n)

theorem fixedTimeRadius_pos {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 < fixedTimeRadius d t n := by
  dsimp [fixedTimeRadius]
  have hr := packetMaxRadius_pos hd (stdVelocityRadius_pos d) (stdVelocityCutoff d)
  positivity

theorem fixedTimeRadius_lt_quarter {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    fixedTimeRadius d t n < t / 4 := by
  have hr := packetMaxRadius_pos hd (stdVelocityRadius_pos d) (stdVelocityCutoff d)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  dsimp [fixedTimeRadius]
  calc
    min (t / 8) (packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) / 2) /
        ((n : ℝ) + 1)
      ≤ min (t / 8) (packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) / 2) :=
        div_le_self (by positivity) hn1
    _ ≤ t / 8 := min_le_left _ _
    _ < t / 4 := by linarith

theorem fixedTimeRadius_lt_maxRadius {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    fixedTimeRadius d t n < packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) := by
  have hr := packetMaxRadius_pos hd (stdVelocityRadius_pos d) (stdVelocityCutoff d)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  dsimp [fixedTimeRadius]
  calc
    min (t / 8) (packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) / 2) /
        ((n : ℝ) + 1)
      ≤ min (t / 8) (packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) / 2) :=
        div_le_self (by positivity) hn1
    _ ≤ packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) / 2 := min_le_right _ _
    _ < packetMaxRadius d (stdVelocityRadius d) (stdVelocityCutoff d) := by linarith

theorem tendsto_fixedTimeRadius (d : ℕ) (t : ℝ) : Tendsto (fixedTimeRadius d t) atTop (𝓝 0) := by
  unfold fixedTimeRadius
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Fixed-time norm inflation sequence (`\label{thm:fixed-time}`, Remark 1,
equations `\eqref{eq:fixed-data}` and `\eqref{eq:fixed-conclusion}`)**:
with $t_* = \text{fixedTimeMax } d > 0$, $K_x = \text{commonSpatialBox } d$, and
$R = \text{stdVelocityRadius } d$ independent of $p$, $t$, and $n$, for every $1 \le p < \infty$
and every $t \in (0, t_*)$, the sequence $f_{0,n}^{(t)} = f_0^{t, r_n}$ satisfies
$f_{0,n}^{(t)} \in \mathcal{D}$, $0 \le f_{0,n}^{(t)} \le 1$,
$\mathrm{supp}\, f_{0,n}^{(t)} \subset K_x \times B_R$, $\|f_{0,n}^{(t)}\|_{X_p} \to 0$,
and $\|f_{0,n}^{(t)}\|_{L^1_{x,v}} \to 0$, while every associated classical Vlasov--Poisson
solution $f_n^{(t)}$ satisfies $\|f_n^{(t)}(t)\|_{X_p} \ge 1$ for every $n$. -/
theorem fixed_time_inflation_sequence {d : ℕ} (hd : 1 ≤ d) {σ p t : ℝ}
    (hσ : |σ| ≤ 1) (hp : 1 ≤ p) (ht : t ∈ Set.Ioo 0 (fixedTimeMax d)) :
    (∀ n, IsAdmissibleDatum (fixedTimePacketDatum d t n)) ∧
    (∀ n z, 0 ≤ fixedTimePacketDatum d t n z ∧ fixedTimePacketDatum d t n z ≤ 1) ∧
    (∀ n x v, fixedTimePacketDatum d t n (x, v) ≠ 0 →
      x ∈ commonSpatialBox d ∧ ‖v‖ < stdVelocityRadius d) ∧
    Tendsto (fun n ↦ xLpVInftyNorm p (fixedTimePacketDatum d t n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ z : PhaseSpace d, fixedTimePacketDatum d t n z) atTop (𝓝 0) ∧
    (∀ n (f : ℝ → PhaseSpace d → ℝ),
      IsVlasovPoissonClassicalSol d σ (fixedTimePacketDatum d t n) f →
      1 ≤ xLpVInftyNorm p (f t)) := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (packetMaxSpacing_le_one _)
  have hadm : ∀ n, IsAdmissibleDatum (fixedTimePacketDatum d t n) ∧
      (∀ z, 0 ≤ fixedTimePacketDatum d t n z ∧ fixedTimePacketDatum d t n z ≤ 1) ∧
      (∀ x v, fixedTimePacketDatum d t n (x, v) ≠ 0 →
        x ∈ commonSpatialBox d ∧ ‖v‖ < stdVelocityRadius d) := fun n ↦
    isAdmissibleDatum_packetDatum (isSpatialCutoff_stdSpatialCutoff d)
      (isVelocityCutoff_stdVelocityCutoff d) ht0 ht1.le (fixedTimeRadius_pos hd ht0 n)
      (fixedTimeRadius_lt_quarter hd ht0 n)
  have hXp_lim : Tendsto (fun n ↦ xLpVInftyNorm p (fixedTimePacketDatum d t n)) atTop (𝓝 0) := by
    have h_upper : Tendsto
        (fun n ↦ packetXpConst d ^ (1 / p) * (fixedTimeRadius d t n / t) ^ ((d : ℝ) / p))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ fixedTimeRadius d t n / t) atTop (𝓝 0) := by
        simpa using (tendsto_fixedTimeRadius d t).div_const t
      have hrpow : Tendsto (fun n ↦ (fixedTimeRadius d t n / t) ^ ((d : ℝ) / p)) atTop (𝓝 0) := by
        simpa [Real.zero_rpow (by positivity : ((d : ℝ) / p) ≠ 0)] using
          hdiv.rpow_const (Or.inr (by positivity : 0 ≤ (d : ℝ) / p))
      simpa using hrpow.const_mul (packetXpConst d ^ (1 / p))
    refine squeeze_zero (fun n ↦ xLpVInftyNorm_nonneg p _) (fun n ↦ ?_) h_upper
    exact packetDatum_xLpVInftyNorm_le hp (isSpatialCutoff_stdSpatialCutoff d)
      (isVelocityCutoff_stdVelocityCutoff d) ht0 ht1 (fixedTimeRadius_pos hd ht0 n)
      (fixedTimeRadius_lt_quarter hd ht0 n)
  have hL1_lim :
      Tendsto (fun n ↦ ∫ z : PhaseSpace d, fixedTimePacketDatum d t n z) atTop (𝓝 0) := by
    have h_upper : Tendsto
        (fun n ↦ packetMassConst d (stdVelocityCutoff d) * (fixedTimeRadius d t n / t) ^ d)
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ fixedTimeRadius d t n / t) atTop (𝓝 0) := by
        simpa using (tendsto_fixedTimeRadius d t).div_const t
      have hpow : Tendsto (fun n ↦ (fixedTimeRadius d t n / t) ^ d) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : d ≠ 0)] using hdiv.pow d
      simpa using hpow.const_mul (packetMassConst d (stdVelocityCutoff d))
    refine squeeze_zero (fun n ↦ integral_nonneg fun z ↦ (hadm n).2.1 z |>.1) (fun n ↦ ?_) h_upper
    exact packetDatum_integral_le (isSpatialCutoff_stdSpatialCutoff d)
      (isVelocityCutoff_stdVelocityCutoff d) ht0 ht1 (fixedTimeRadius_pos hd ht0 n)
      (fixedTimeRadius_lt_quarter hd ht0 n)
  refine ⟨fun n ↦ (hadm n).1, fun n ↦ (hadm n).2.1, fun n ↦ (hadm n).2.2,
    hXp_lim, hL1_lim, fun n f hf ↦ ?_⟩
  exact (packet_solution_inflation hd hσ (isSpatialCutoff_stdSpatialCutoff d)
    (isVelocityCutoff_stdVelocityCutoff d) ht0 ht.2 (fixedTimeRadius_pos hd ht0 n)
    (lt_min (fixedTimeRadius_lt_quarter hd ht0 n) (fixedTimeRadius_lt_maxRadius hd ht0 n)) hf).2
    p hp

/-- **Discontinuity of the fixed-time solution map**:
for every $d \ge 1$, $|\sigma| \le 1$, $1 \le p < \infty$, and $t \in (0, t_*)$, no fixed-time
solution operator $S_t$ sending admissible initial data to time-$t$ values of classical
Vlasov--Poisson solutions (with $S_t(0) = 0$) can be continuous at zero from
$(\mathcal{D}, \|\cdot\|_{X_p} + \|\cdot\|_{L^1_{x,v}})$ into $X_p$. -/
theorem fixed_time_solution_map_discontinuous_at_zero {d : ℕ} (hd : 1 ≤ d) {σ p t : ℝ}
    (hσ : |σ| ≤ 1) (hp : 1 ≤ p) (ht : t ∈ Set.Ioo 0 (fixedTimeMax d))
    (S_time : (PhaseSpace d → ℝ) → PhaseSpace d → ℝ)
    (hS_sol : ∀ g, IsAdmissibleDatum g →
      ∃ f, IsVlasovPoissonClassicalSol d σ g f ∧ f t = S_time g) :
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ g, IsAdmissibleDatum g →
      xLpVInftyNorm p g + ∫ z : PhaseSpace d, g z < δ →
      xLpVInftyNorm p (S_time g) < ε) := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (1 / 2) (by norm_num)
  obtain ⟨hadm, _, _, hXp_lim, hL1_lim, hinf⟩ := fixed_time_inflation_sequence hd hσ hp ht
  have hsum_lim :
      Tendsto (fun n ↦ xLpVInftyNorm p (fixedTimePacketDatum d t n) +
        ∫ z : PhaseSpace d, fixedTimePacketDatum d t n z) atTop (𝓝 0) := by
    simpa using hXp_lim.add hL1_lim
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hsum_lim).2 δ hδ_pos).exists
  obtain ⟨f, hf, hft⟩ := hS_sol (fixedTimePacketDatum d t n) (hadm n)
  have hlt := hδ (fixedTimePacketDatum d t n) (hadm n) hn
  have hge := hinf n f hf
  rw [hft] at hge
  linarith

end InflationSequences

/-! ### 2. Free-Transport Discontinuity -/

section FreeTransportDiscontinuity

private lemma one_le_eLpNorm_top_of_continuous {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : g v₀ = 1) :
    1 ≤ eLpNorm g ⊤ volume := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hε1 : (1 : ℝ) ≤ (ε : ℝ)
  · have h1le : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by exact_mod_cast hε1
    exact h1le.trans le_add_self
  · push Not at hε1
    have hopen : IsOpen {v | 1 - (ε : ℝ) < g v} :=
      isOpen_lt continuous_const hg_cont
    have hmem : v₀ ∈ {v | 1 - (ε : ℝ) < g v} := by
      change 1 - (ε : ℝ) < g v₀
      rw [hv₀]
      have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
      linarith
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen v₀ hmem
    have hball_pos : volume (ball v₀ δ) ≠ 0 :=
      (Metric.measure_ball_pos volume v₀ hδ_pos).ne'
    have hsub_le : ENNReal.ofReal (1 - (ε : ℝ)) ≤ eLpNorm g ⊤ volume := by
      rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable]
      by_contra hlt
      push Not at hlt
      have hae : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          ‖g v‖ₑ ≤ eLpNormEssSup g volume :=
        ae_le_eLpNormEssSup
      have hnull : volume {v | ¬ ‖g v‖ₑ ≤ eLpNormEssSup g volume} = 0 :=
        ae_iff.mp hae
      apply hball_pos
      refine measure_mono_null (fun v hv ↦ ?_) hnull
      simp only [Set.mem_ofPred_eq, not_le]
      have hv_gt : 1 - (ε : ℝ) < g v := hball hv
      have hlt_enorm : ENNReal.ofReal (1 - (ε : ℝ)) < ‖g v‖ₑ := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mpr
          (hv_gt.trans_le (le_abs_self _))
      exact hlt.trans hlt_enorm
    have hadd : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - (ε : ℝ)) + (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (by linarith) (NNReal.coe_nonneg ε)]
      simp
    exact hadd.trans (add_le_add_left hsub_le _)

/-- Free-transport lower bound on packet initial data: for every $d \ge 1$, $1 \le p < \infty$,
$h \in (0, 1)$, and $0 < r < h / 4$, $\|U(h) f_0^{h,r}\|_{X_p} \ge 1$. -/
theorem free_transport_packet_lower_bound {d : ℕ} {R p : ℝ} (hp : 1 ≤ p)
    {η ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) (hψ : IsVelocityCutoff R ψ)
    {h r : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hr0 : 0 < r) (hrh : r < h / 4) :
    1 ≤ xLpVInftyNorm p (KineticTransport.kineticStream h (packetDatum d η ψ h r)) := by
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hR : 0 < R := by linarith [hψ.1]
  obtain ⟨hadm, h01, hsupp⟩ := isAdmissibleDatum_packetDatum hη hψ hh0 hh1.le hr0 hrh
  have hcont_U : Continuous (KineticTransport.kineticStream h (packetDatum d η ψ h r)) :=
    hadm.1.continuous.comp (by fun_prop)
  have h01_U : ∀ z, 0 ≤ KineticTransport.kineticStream h (packetDatum d η ψ h r) z ∧
      KineticTransport.kineticStream h (packetDatum d η ψ h r) z ≤ 1 := fun z ↦ h01 _
  have hfin_top :
      xLpVInftyENorm p (KineticTransport.kineticStream h (packetDatum d η ψ h r)) ≠ ⊤ := by
    refine (xLpVInftyNorm_le_measure_rpow_of_support hp hcont_U
      (S := closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 * Real.sqrt d + h * R))
      h01_U measurableSet_closedBall measure_closedBall_lt_top.ne fun x v hne ↦ ?_).1
    dsimp [KineticTransport.kineticStream_apply] at hne
    obtain ⟨hx_box, hv_R⟩ := hsupp (x - h • v) v hne
    rw [mem_closedBall_zero_iff]
    have hsub_norm : ‖x - h • v‖ ≤ 3 * Real.sqrt d := by
      have hsq : ‖x - h • v‖ ^ 2 ≤ (3 * Real.sqrt d) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          ∑ i : Fin d, ‖(x - h • v) i‖ ^ 2
            ≤ ∑ _i : Fin d, (3 : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs]
              have hi := hx_box i
              have habs : |(x - h • v) i| ≤ 3 := abs_le.mpr ⟨by linarith [hi.1], hi.2⟩
              exact sq_le_sq.mpr
                (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_abs]; exact habs)
          _ = (d : ℝ) * 9 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num
          _ = (3 * Real.sqrt d) ^ 2 := by
              have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
              nlinarith
      nlinarith [norm_nonneg (x - h • v)]
    calc
      ‖x‖ = ‖(x - h • v) + h • v‖ := by congr 1; abel
      _ ≤ ‖x - h • v‖ + ‖h • v‖ := norm_add_le _ _
      _ ≤ 3 * Real.sqrt d + h * R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
          gcongr
  refine one_le_xLpVInftyNorm_of_unitCube hp hfin_top fun x hx ↦ ?_
  set z := nearestGridPoint d h x
  set v₀ := targetVelocity d h x
  obtain ⟨hz_grid, _⟩ := nearestGridPoint_mem_and_dist hh0 hh1 hx
  obtain ⟨hv₀_free, hv₀_norm⟩ := targetVelocity_spec hh0 hh1 hx
  have hv₀_2 : ‖v₀‖ ≤ 2 * Real.sqrt d := by linarith [Real.sqrt_nonneg d]
  have hval1 : KineticTransport.kineticStream h (packetDatum d η ψ h r) (x, v₀) = 1 := by
    rw [KineticTransport.kineticStream_apply, packetDatum_apply, hv₀_free,
      packetSpatialProfile_eq_one_of_ball hη hh0 hr0 hrh hz_grid (by simp [hr0]),
      hψ.2.2.2.2.1 _ hv₀_2, mul_one]
  exact one_le_eLpNorm_top_of_continuous
    (hcont_U.comp (continuous_const.prodMk continuous_id)) hval1

/-- **Corollary 4, fixed-time assertion**:
for every $d \ge 1$, $1 \le p < \infty$, and $h \in (0, 1)$, the fixed-time free-transport map
$U(h) : (\mathcal{D}, \|\cdot\|_{X_p} + \|\cdot\|_{L^1_{x,v}}) \to X_p$ is discontinuous at zero. -/
theorem free_transport_fixed_time_discontinuous_at_zero {d : ℕ} (hd : 1 ≤ d) {p h : ℝ}
    (hp : 1 ≤ p) (hh0 : 0 < h) (hh1 : h < 1) :
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ g : PhaseSpace d → ℝ, IsAdmissibleDatum g →
      xLpVInftyNorm p g + ∫ z : PhaseSpace d, g z < δ →
      xLpVInftyNorm p (KineticTransport.kineticStream h g) < ε) := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (1 / 2) (by norm_num)
  let r : ℕ → ℝ := fun n ↦ (h / 8) / ((n : ℝ) + 1)
  let g : ℕ → PhaseSpace d → ℝ := fun n ↦
    packetDatum d (stdSpatialCutoff d) (stdVelocityCutoff d) h (r n)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hr_lt : ∀ n, r n < h / 4 := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      r n = (h / 8) / ((n : ℝ) + 1) := rfl
      _ ≤ h / 8 := div_le_self (by positivity) hn1
      _ < h / 4 := by linarith
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hXp_lim : Tendsto (fun n ↦ xLpVInftyNorm p (g n)) atTop (𝓝 0) := by
    have h_upper : Tendsto
        (fun n ↦ packetXpConst d ^ (1 / p) * (r n / h) ^ ((d : ℝ) / p)) atTop (𝓝 0) := by
      have hp0 : 0 < p := by linarith
      have hdiv : Tendsto (fun n ↦ r n / h) atTop (𝓝 0) := by simpa using hr_lim.div_const h
      have hrpow : Tendsto (fun n ↦ (r n / h) ^ ((d : ℝ) / p)) atTop (𝓝 0) := by
        simpa [Real.zero_rpow (by positivity : ((d : ℝ) / p) ≠ 0)] using
          hdiv.rpow_const (Or.inr (by positivity : 0 ≤ (d : ℝ) / p))
      simpa using hrpow.const_mul (packetXpConst d ^ (1 / p))
    refine squeeze_zero (fun n ↦ xLpVInftyNorm_nonneg p _) (fun n ↦ ?_) h_upper
    exact packetDatum_xLpVInftyNorm_le hp (isSpatialCutoff_stdSpatialCutoff d)
      (isVelocityCutoff_stdVelocityCutoff d) hh0 hh1 (hr_pos n) (hr_lt n)
  have hL1_lim : Tendsto (fun n ↦ ∫ z : PhaseSpace d, g n z) atTop (𝓝 0) := by
    have h_upper : Tendsto
        (fun n ↦ packetMassConst d (stdVelocityCutoff d) * (r n / h) ^ d) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ r n / h) atTop (𝓝 0) := by simpa using hr_lim.div_const h
      have hpow : Tendsto (fun n ↦ (r n / h) ^ d) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : d ≠ 0)] using hdiv.pow d
      simpa using hpow.const_mul (packetMassConst d (stdVelocityCutoff d))
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) h_upper
    · exact integral_nonneg fun z ↦
        (isAdmissibleDatum_packetDatum (isSpatialCutoff_stdSpatialCutoff d)
          (isVelocityCutoff_stdVelocityCutoff d) hh0 hh1.le (hr_pos n) (hr_lt n)).2.1 z |>.1
    · exact packetDatum_integral_le (isSpatialCutoff_stdSpatialCutoff d)
        (isVelocityCutoff_stdVelocityCutoff d) hh0 hh1 (hr_pos n) (hr_lt n)
  have hsum_lim :
      Tendsto (fun n ↦ xLpVInftyNorm p (g n) + ∫ z : PhaseSpace d, g n z) atTop (𝓝 0) := by
    simpa using hXp_lim.add hL1_lim
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hsum_lim).2 δ hδ_pos).exists
  have hadm := (isAdmissibleDatum_packetDatum (isSpatialCutoff_stdSpatialCutoff d)
    (isVelocityCutoff_stdVelocityCutoff d) hh0 hh1.le (hr_pos n) (hr_lt n)).1
  have hlt := hδ (g n) hadm hn
  dsimp [g] at hlt
  have hge := free_transport_packet_lower_bound hp (isSpatialCutoff_stdSpatialCutoff d)
    (isVelocityCutoff_stdVelocityCutoff d) hh0 hh1 (hr_pos n) (hr_lt n)
  linarith

/-- **Corollary 4, trajectory assertion**:
for every $d \ge 1$, $1 \le p < \infty$, and $T > 0$, the free-transport trajectory map
$\mathcal{U}_T : (\mathcal{D}, \|\cdot\|_{X_p} + \|\cdot\|_{L^1_{x,v}}) \to L^\infty([0, T]; X_p)$
is discontinuous at zero. -/
theorem free_transport_trajectory_discontinuous_at_zero {d : ℕ} (hd : 1 ≤ d) {p T : ℝ}
    (hp : 1 ≤ p) (hT : 0 < T) :
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ g : PhaseSpace d → ℝ, IsAdmissibleDatum g →
      xLpVInftyNorm p g + ∫ z : PhaseSpace d, g z < δ →
      ∀ s ∈ Set.Icc 0 T, xLpVInftyNorm p (KineticTransport.kineticStream s g) < ε) := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (1 / 2) (by norm_num)
  obtain ⟨⟨ht_lim, ht_pos⟩, hadm, _, _, hXp_lim, hL1_lim, _⟩ :=
    norm_inflation_sequence hd (σ := 0) (by norm_num) hp
  have hsum_lim :
      Tendsto (fun n ↦ xLpVInftyNorm p (diagPacketDatum d n) +
        ∫ z : PhaseSpace d, diagPacketDatum d n z) atTop (𝓝 0) := by
    simpa using hXp_lim.add hL1_lim
  have hev_small : ∀ᶠ n in atTop,
      xLpVInftyNorm p (diagPacketDatum d n) + ∫ z : PhaseSpace d, diagPacketDatum d n z < δ :=
    (tendsto_order.mp hsum_lim).2 δ hδ_pos
  have hev_time : ∀ᶠ n in atTop, diagSpacing d n < T :=
    (tendsto_order.mp ht_lim).2 T hT
  obtain ⟨n, hn_small, hn_time⟩ := (hev_small.and hev_time).exists
  have hh0 := diagSpacing_pos hd n
  have hh1 : diagSpacing d n < 1 := (diagSpacing_le_quarter hd n).trans_lt (by norm_num)
  have hr0 : 0 < diagSpacing d n ^ 3 := pow_pos hh0 3
  have hrh := diagSpacing_cube_lt_quarter hd n
  have hlt := hδ (diagPacketDatum d n) (hadm n) hn_small (diagSpacing d n)
    ⟨hh0.le, hn_time.le⟩
  dsimp [diagPacketDatum] at hlt
  have hge := free_transport_packet_lower_bound hp (isSpatialCutoff_stdSpatialCutoff d)
    (isVelocityCutoff_stdVelocityCutoff d) hh0 hh1 hr0 hrh
  linarith

end FreeTransportDiscontinuity

/-! ### 3. Reversed Norm, Endpoints, Weighted Envelopes, and Uniform Output Bound -/

section EndpointsAndComparison

/-- Extended reversed mixed-norm seminorm $\|g\|_{L_v^\infty L_x^p}$ in `ℝ≥0∞`, taking $L_x^p$
first and $L_v^\infty$ second (Section 3.3). -/
def vLInftyXLpENorm {d : ℕ} (p : ℝ) (g : PhaseSpace d → ℝ) : ℝ≥0∞ :=
  MeasureTheory.eMixedLpNorm g (ENNReal.ofReal p) ⊤ volume volume

/-- Real-valued reversed mixed-norm seminorm $\|g\|_{L_v^\infty L_x^p} \in \mathbb{R}$. -/
def vLInftyXLpNorm {d : ℕ} (p : ℝ) (g : PhaseSpace d → ℝ) : ℝ :=
  MeasureTheory.mixedLpNorm g (ENNReal.ofReal p) ⊤ volume volume

/-- **Invariance of the reversed norm $L_v^\infty L_x^p$ under free transport** (Section 3.3):
$\|U(t) g\|_{L_v^\infty L_x^p} = \|g\|_{L_v^\infty L_x^p}$ for all $t \in \mathbb{R}$. -/
theorem vLInftyXLpENorm_kineticStream {d : ℕ} (t p : ℝ) (g : PhaseSpace d → ℝ) :
    vLInftyXLpENorm p (KineticTransport.kineticStream t g) = vLInftyXLpENorm p g := by
  dsimp [vLInftyXLpENorm]
  rw [MeasureTheory.eMixedLpNorm_def, MeasureTheory.eMixedLpNorm_def]
  congr 1
  ext v
  have hmp : MeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x - t • v) volume volume :=
    measurePreserving_sub_right volume (t • v)
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ x - t • v) :=
    (MeasurableEquiv.subRight (t • v)).measurableEmbedding
  change eLpNorm ((fun x ↦ g (x, v)) ∘ (fun x ↦ x - t • v)) (ENNReal.ofReal p) volume =
    eLpNorm (fun x ↦ g (x, v)) (ENNReal.ofReal p) volume
  rw [← hemb.eLpNorm_map_measure, hmp.map_eq]

/-- Real-valued invariance $\|U(t) g\|_{L_v^\infty L_x^p} = \|g\|_{L_v^\infty L_x^p}$. -/
theorem vLInftyXLpNorm_kineticStream {d : ℕ} (t p : ℝ) (g : PhaseSpace d → ℝ) :
    vLInftyXLpNorm p (KineticTransport.kineticStream t g) = vLInftyXLpNorm p g :=
  congrArg ENNReal.toReal (vLInftyXLpENorm_kineticStream t p g)

/-- **Endpoint $p = \infty$ preservation** (Section 3.3): along any classical solution $f$ of
Vlasov--Poisson, $\|f(t)\|_{L^\infty_{x,v}} = \|f_0\|_{L^\infty_{x,v}}$ for all $t \ge 0$. -/
theorem endpoint_LInfty_eq_initial {d : ℕ} {σ : ℝ} {f₀ : PhaseSpace d → ℝ}
    {f : ℝ → PhaseSpace d → ℝ} (hf : IsVlasovPoissonClassicalSol d σ f₀ f)
    {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (f t) ⊤ volume = eLpNorm f₀ ⊤ volume :=
  eLpNorm_eq_of_classicalSol hf ht ⊤

/-- **Uniform phase-space $L^q_{x,v}$ bound** (Section 3.3): for any classical solution $f$ with
$0 \le f_0 \le 1$, $1 \le q < \infty$, and $t \ge 0$,
$\|f(t)\|_{L^q_{x,v}}^q \le \iint_{\mathbb{R}^{2d}} f_0\,dx\,dv$. -/
theorem eLpNorm_rpow_le_integral_of_classicalSol {d : ℕ} {σ q : ℝ} (hq : 1 ≤ q)
    {f₀ : PhaseSpace d → ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsVlasovPoissonClassicalSol d σ f₀ f)
    (h01 : ∀ z, 0 ≤ f₀ z ∧ f₀ z ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (f t) (ENNReal.ofReal q) volume ^ q ≤ ENNReal.ofReal (∫ z : PhaseSpace d, f₀ z) := by
  have hq0 : 0 < q := by linarith
  have hfin : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have htop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcont₀ : Continuous f₀ := by
    rw [← hf.1]
    exact hf.2.1.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K₀, hK₀, hsupp₀⟩ := hf.2.2.1 0 le_rfl
  have hcs₀ : HasCompactSupport f₀ :=
    HasCompactSupport.of_support_subset_isCompact hK₀ fun z hz ↦ by
      by_contra hzK
      apply hz
      rw [← hf.1]
      exact hsupp₀ 0 ⟨le_rfl, le_rfl⟩ z hzK
  have hint₀ : Integrable f₀ (volume.prod volume) :=
    hcont₀.integrable_of_hasCompactSupport hcs₀
  rw [eLpNorm_eq_of_classicalSol hf ht (ENNReal.ofReal q),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hfin htop hcont₀.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  calc
    ∫⁻ z : PhaseSpace d, ‖f₀ z‖ₑ ^ q
      ≤ ∫⁻ z : PhaseSpace d, ENNReal.ofReal (f₀ z) := by
        refine lintegral_mono fun z ↦ ?_
        rw [Real.eNorm_eq_ofReal (h01 z).1,
          ENNReal.ofReal_rpow_of_nonneg (h01 z).1 hq0.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_le_one (h01 z).1 (h01 z).2 hq)
    _ = ENNReal.ofReal (∫ z : PhaseSpace d, f₀ z) :=
        (ofReal_integral_eq_lintegral_ofReal hint₀
          (ae_of_all (volume.prod volume) fun z ↦ (h01 z).1)).symm

/-- Japanese bracket $\langle v \rangle = \sqrt{1 + \|v\|^2}$. -/
def japaneseBracket {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (1 + ‖v‖ ^ 2)

theorem one_le_japaneseBracket {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    1 ≤ japaneseBracket v := by
  dsimp [japaneseBracket]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v‖])

/-- Weighted velocity supremum envelope
$G_0(x) = \mathrm{ess\,sup}_{v \in \mathbb{R}^d} \langle v \rangle^m |g(x, v)|$
for comparison with Nguyen (`\cite{NguyenFractionalVP}`, Section 3.3). -/
def nguyenEnvelopeZero {d : ℕ} (m : ℝ) (g : PhaseSpace d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  eLpNorm (fun v ↦ japaneseBracket v ^ m * |g (x, v)|) ⊤ volume

/-- Weighted fractional velocity Hölder envelope
$G_\theta(x) = \mathrm{ess\,sup}_{v \in \mathbb{R}^d,\, 0 < \|w\| \le 1}
\langle v \rangle^m \frac{|g(x, v + w) - g(x, v)|}{\|w\|^\theta}$
for comparison with Nguyen (`\cite{NguyenFractionalVP}`, Section 3.3). -/
def nguyenEnvelopeHolder {d : ℕ} (m θ : ℝ) (g : PhaseSpace d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (w : EuclideanSpace ℝ (Fin d)) (_ : 0 < ‖w‖ ∧ ‖w‖ ≤ 1),
    eLpNorm (fun v ↦ japaneseBracket v ^ m * (|g (x, v + w) - g (x, v)| / ‖w‖ ^ θ)) ⊤ volume

private lemma exists_nguyenEnvelope_const {d : ℕ} {R m : ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsVelocityCutoff R ψ) :
    ∃ C_env : ℝ, 0 < C_env ∧
      (∀ v : EuclideanSpace ℝ (Fin d), japaneseBracket v ^ m * |ψ v| ≤ C_env) ∧
      (∀ (v w : EuclideanSpace ℝ (Fin d)) {θ : ℝ},
        0 < ‖w‖ → ‖w‖ ≤ 1 → 0 < θ → θ ≤ 1 →
        japaneseBracket v ^ m * (|ψ (v + w) - ψ v| / ‖w‖ ^ θ) ≤ C_env) := by
  have hR : 0 < R := by linarith [hψ.1, Real.sqrt_nonneg d]
  have hψ_cd : ContDiff ℝ ∞ ψ := hψ.2.1
  have hψ_cs : HasCompactSupport ψ := hψ.2.2.1
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by decide)
  have hfderiv_cont : Continuous (fderiv ℝ ψ) :=
    (hψ_cd.fderiv_right (m := 0) (by decide)).continuous
  have hfderiv_cs : HasCompactSupport (fderiv ℝ ψ) :=
    hψ_cs.fderiv ℝ
  obtain ⟨L, hL⟩ := hfderiv_cs.exists_bound_of_continuous hfderiv_cont
  let L₀ : ℝ := max 1 L
  have hL₀ : 1 ≤ L₀ := le_max_left 1 L
  have hlip : LipschitzWith ⟨L₀, by positivity⟩ ψ :=
    lipschitzWith_of_nnNorm_fderiv_le hψ_diff fun v ↦
      Subtype.mk_le_mk.mpr ((hL v).trans (le_max_right 1 L))
  let W₀ : ℝ := max 1 ((1 + (R + 1) ^ 2) ^ (m / 2))
  have hW₀ : 1 ≤ W₀ := le_max_left 1 _
  have hjb_bound : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ R + 1 → japaneseBracket v ^ m ≤ W₀ := by
    intro v hv
    have hjb1 : 1 ≤ japaneseBracket v := one_le_japaneseBracket v
    by_cases hm : 0 ≤ m
    · have hjb_le : japaneseBracket v ≤ Real.sqrt (1 + (R + 1) ^ 2) := by
        dsimp [japaneseBracket]
        refine Real.sqrt_le_sqrt ?_
        gcongr
      calc
        japaneseBracket v ^ m
          ≤ Real.sqrt (1 + (R + 1) ^ 2) ^ m := Real.rpow_le_rpow (by positivity) hjb_le hm
        _ = ((1 + (R + 1) ^ 2) ^ ((1 : ℝ) / 2)) ^ m := by rw [Real.sqrt_eq_rpow]
        _ = (1 + (R + 1) ^ 2) ^ (m / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            ring_nf
        _ ≤ W₀ := le_max_right 1 _
    · push Not at hm
      calc
        japaneseBracket v ^ m
          ≤ (1 : ℝ) ^ m := Real.rpow_le_rpow_of_nonpos zero_lt_one hjb1 hm.le
        _ = 1 := Real.one_rpow m
        _ ≤ W₀ := hW₀
  refine ⟨W₀ * L₀, by positivity, fun v ↦ ?_, fun v w {θ} hw0 hw1 hθ0 hθ1 ↦ ?_⟩
  · by_cases hv : ψ v = 0
    · simp [hv, mul_nonneg (by positivity : 0 ≤ W₀) (by positivity : 0 ≤ L₀)]
    · have hvR : ‖v‖ ≤ R + 1 := (hψ.2.2.2.2.2 v hv).le.trans (by linarith)
      have hψ1 : |ψ v| ≤ 1 := by
        rw [abs_of_nonneg (hψ.2.2.2.1 v).1]
        exact (hψ.2.2.2.1 v).2
      calc
        japaneseBracket v ^ m * |ψ v|
          ≤ W₀ * 1 := mul_le_mul (hjb_bound v hvR) hψ1 (abs_nonneg _) (by positivity)
        _ ≤ W₀ * L₀ := mul_le_mul_of_nonneg_left hL₀ (by positivity)
  · by_cases hboth : ψ (v + w) = 0 ∧ ψ v = 0
    · simp [hboth.1, hboth.2, mul_nonneg (by positivity : 0 ≤ W₀) (by positivity : 0 ≤ L₀)]
    · have hvR : ‖v‖ ≤ R + 1 := by
        by_cases hv : ψ v = 0
        · have hvw : ψ (v + w) ≠ 0 := fun h ↦ hboth ⟨h, hv⟩
          have hvwR : ‖v + w‖ < R := hψ.2.2.2.2.2 (v + w) hvw
          calc
            ‖v‖ = ‖(v + w) - w‖ := by congr 1; abel
            _ ≤ ‖v + w‖ + ‖w‖ := norm_sub_le _ _
            _ ≤ R + 1 := add_le_add hvwR.le hw1
        · exact (hψ.2.2.2.2.2 v hv).le.trans (by linarith)
      have hdiff_le : |ψ (v + w) - ψ v| ≤ L₀ * ‖w‖ := by
        have hd := hlip.dist_le_mul (v + w) v
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hd
        exact hd
      have hpow_le : ‖w‖ ≤ ‖w‖ ^ θ := by
        calc
          ‖w‖ = ‖w‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ‖w‖ ^ θ := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 hθ1
      have hquot_le : |ψ (v + w) - ψ v| / ‖w‖ ^ θ ≤ L₀ := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hw0 θ)]
        exact hdiff_le.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      exact mul_le_mul (hjb_bound v hvR) hquot_le (by positivity) (by positivity)

/-- **Pointwise weighted velocity envelope bound** (Section 3.3, comparison with
`\cite{NguyenFractionalVP}`): for $f_0^{h,r}(x, v) = a_{h,r}(x) \psi(v)$ and $0 < \theta \le 1$,
$G_0(x) + G_\theta(x) \le C_{m,\theta,\psi} a_{h,r}(x)$. -/
theorem packetDatum_nguyenEnvelopes_le {d : ℕ} {R m : ℝ}
    {η ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) (hψ : IsVelocityCutoff R ψ) :
    ∃ C_env : ℝ, 0 < C_env ∧
      ∀ {h r θ : ℝ}, 0 < h → 0 < r → r < h / 4 → 0 < θ → θ ≤ 1 →
      ∀ x : EuclideanSpace ℝ (Fin d),
        nguyenEnvelopeZero m (packetDatum d η ψ h r) x ≤
          ENNReal.ofReal (C_env * packetSpatialProfile d η h r x) ∧
        nguyenEnvelopeHolder m θ (packetDatum d η ψ h r) x ≤
          ENNReal.ofReal (C_env * packetSpatialProfile d η h r x) := by
  obtain ⟨C_env, hC_pos, hG0_pt, hGθ_pt⟩ := exists_nguyenEnvelope_const (m := m) hψ
  refine ⟨C_env, hC_pos, fun {h r θ} hh hr hrh hθ0 hθ1 x ↦ ?_⟩
  have ha_nonneg : 0 ≤ packetSpatialProfile d η h r x :=
    (packetSpatialProfile_range hη hh hr hrh x).1
  have hjb_cont : Continuous (japaneseBracket (d := d)) :=
    (continuous_const.add (continuous_norm.pow 2)).sqrt
  have hjb_pow : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket v ^ m) :=
    hjb_cont.rpow_const fun v ↦ Or.inl (by linarith [one_le_japaneseBracket v])
  have hjb_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < japaneseBracket v ^ m :=
    fun v ↦ Real.rpow_pos_of_pos (by linarith [one_le_japaneseBracket v]) m
  refine ⟨?_, ?_⟩
  · have hmeas0 : AEStronglyMeasurable
        (fun v : EuclideanSpace ℝ (Fin d) ↦
          japaneseBracket v ^ m * |packetDatum d η ψ h r (x, v)|) volume := by
      simp only [packetDatum_apply]
      exact (hjb_pow.mul (continuous_const.mul hψ.2.1.continuous).abs).aestronglyMeasurable
    dsimp [nguyenEnvelopeZero]
    rw [eLpNorm_exponent_top hmeas0]
    refine eLpNormEssSup_le_of_ae_bound (C := C_env * packetSpatialProfile d η h r x)
      (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun v ↦ ?_)
    have hval_nonneg : 0 ≤ japaneseBracket v ^ m * |packetDatum d η ψ h r (x, v)| :=
      mul_nonneg (hjb_pos v).le (abs_nonneg _)
    rw [Real.norm_of_nonneg hval_nonneg]
    simp only [packetDatum_apply]
    rw [abs_mul, abs_of_nonneg ha_nonneg]
    calc
      japaneseBracket v ^ m * (packetSpatialProfile d η h r x * |ψ v|)
        = (japaneseBracket v ^ m * |ψ v|) * packetSpatialProfile d η h r x := by ring
      _ ≤ C_env * packetSpatialProfile d η h r x :=
          mul_le_mul_of_nonneg_right (hG0_pt v) ha_nonneg
  · refine iSup₂_le fun w hw ↦ ?_
    have hmeas_w : AEStronglyMeasurable
        (fun v : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket v ^ m *
          (|packetDatum d η ψ h r (x, v + w) - packetDatum d η ψ h r (x, v)| / ‖w‖ ^ θ))
        volume := by
      simp only [packetDatum_apply]
      have hψ_shift : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ψ (v + w)) :=
        hψ.2.1.continuous.comp (continuous_id.add continuous_const)
      exact (hjb_pow.mul
        (((continuous_const.mul hψ_shift).sub
          (continuous_const.mul hψ.2.1.continuous)).abs.div_const _)).aestronglyMeasurable
    rw [eLpNorm_exponent_top hmeas_w]
    refine eLpNormEssSup_le_of_ae_bound (C := C_env * packetSpatialProfile d η h r x)
      (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun v ↦ ?_)
    have hval_nonneg : 0 ≤ japaneseBracket v ^ m *
        (|packetDatum d η ψ h r (x, v + w) - packetDatum d η ψ h r (x, v)| / ‖w‖ ^ θ) :=
      mul_nonneg (hjb_pos v).le (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg w) θ))
    rw [Real.norm_of_nonneg hval_nonneg]
    simp only [packetDatum_apply]
    rw [← mul_sub, abs_mul, abs_of_nonneg ha_nonneg, mul_div_assoc]
    calc
      japaneseBracket v ^ m *
          (packetSpatialProfile d η h r x * (|ψ (v + w) - ψ v| / ‖w‖ ^ θ))
        = (japaneseBracket v ^ m * (|ψ (v + w) - ψ v| / ‖w‖ ^ θ)) *
            packetSpatialProfile d η h r x := by ring
      _ ≤ C_env * packetSpatialProfile d η h r x :=
          mul_le_mul_of_nonneg_right (hGθ_pt v w hw.1 hw.2 hθ0 hθ1) ha_nonneg

/-- **Convergence of mass and Nguyen weighted velocity envelopes** (Section 3.3, comparison
with `\cite{NguyenFractionalVP}`): for every $d \ge 1$, $1 \le p < \infty$ (in particular $p > d$),
$m \in \mathbb{R}$ (in particular $m > d + 1$), and $0 < \theta \le 1$,
$\|f_0^{h_n, r_n}\|_{L^1_{x,v}} + \|G_0\|_{L^p_x} + \|G_\theta\|_{L^p_x} \to 0$
whenever $r_n / h_n \to 0$. -/
theorem packetDatum_nguyenEnvelopes_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {R p m θ : ℝ}
    (hp : 1 ≤ p) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {η ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) (hψ : IsVelocityCutoff R ψ)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh1 : ∀ n, h n < 1)
    (hr0 : ∀ n, 0 < r n) (hrh : ∀ n, r n < h n / 4)
    (hratio : Tendsto (fun n ↦ r n / h n) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      (∫ q : PhaseSpace d, packetDatum d η ψ (h n) (r n) q) +
      (eLpNorm (nguyenEnvelopeZero m (packetDatum d η ψ (h n) (r n)))
        (ENNReal.ofReal p) volume).toReal +
      (eLpNorm (nguyenEnvelopeHolder m θ (packetDatum d η ψ (h n) (r n)))
        (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hfin : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have htop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC_xp : 0 < packetXpConst d := lt_of_lt_of_le zero_lt_one (one_le_packetXpConst d)
  obtain ⟨C_env, hC_pos, hG_pt⟩ := packetDatum_nguyenEnvelopes_le (m := m) hη hψ
  have hψ_eLp : eLpNorm ψ ⊤ volume = 1 := by
    refine le_antisymm ?_
      (one_le_eLpNorm_top_of_continuous hψ.2.1.continuous
        (hψ.2.2.2.2.1 0 (by simp)))
    rw [eLpNorm_exponent_top hψ.2.1.continuous.aestronglyMeasurable, ← ENNReal.ofReal_one]
    refine eLpNormEssSup_le_of_ae_bound (C := 1)
      (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun v ↦ ?_)
    rw [Real.norm_of_nonneg (hψ.2.2.2.1 v).1]
    exact (hψ.2.2.2.1 v).2
  have ha_Lp : ∀ n,
      eLpNorm (fun x ↦ ENNReal.ofReal (C_env * packetSpatialProfile d η (h n) (r n) x))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C_env * packetXpConst d ^ (1 / p) * (r n / h n) ^ ((d : ℝ) / p)) := by
    intro n
    have ha_cd : ContDiff ℝ ∞ (packetSpatialProfile d η (h n) (r n)) := by
      rw [packetSpatialProfile_def]
      refine ContDiff.sum fun z _ ↦ hη.1.comp (by fun_prop)
    have hdat_cont : Continuous (packetDatum d η ψ (h n) (r n)) :=
      (ha_cd.continuous.comp continuous_fst).mul (hψ.2.1.continuous.comp continuous_snd)
    have hpt_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (C_env * packetSpatialProfile d η (h n) (r n) x) =
          ‖C_env‖ₑ * eLpNorm (fun v ↦ packetDatum d η ψ (h n) (r n) (x, v)) ⊤ volume := by
      intro x
      have ha_nonneg : 0 ≤ packetSpatialProfile d η (h n) (r n) x :=
        (packetSpatialProfile_range hη (hh0 n) (hr0 n) (hrh n) x).1
      have hfun_eq : (fun v ↦ packetDatum d η ψ (h n) (r n) (x, v)) =
          packetSpatialProfile d η (h n) (r n) x • ψ := rfl
      have hsmul : eLpNorm (fun v ↦ packetDatum d η ψ (h n) (r n) (x, v)) ⊤ volume =
          ‖packetSpatialProfile d η (h n) (r n) x‖ₑ * eLpNorm ψ ⊤ volume := by
        rw [hfun_eq, eLpNorm_const_smul]
      rw [hsmul, hψ_eLp, mul_one, Real.eNorm_eq_ofReal hC_pos.le,
        Real.eNorm_eq_ofReal ha_nonneg, ← ENNReal.ofReal_mul hC_pos.le]
    have heLp_eq : eLpNorm (fun x ↦ ENNReal.ofReal (C_env * packetSpatialProfile d η (h n) (r n) x))
        (ENNReal.ofReal p) volume =
        ENNReal.ofReal C_env * xLpVInftyENorm p (packetDatum d η ψ (h n) (r n)) := by
      have haemeas_v : AEMeasurable
          (fun x ↦ eLpNorm (fun v ↦ packetDatum d η ψ (h n) (r n) (x, v)) ⊤ volume) volume :=
        hdat_cont.aestronglyMeasurable.eLpNorm_prod_right.aemeasurable
      have hmeas_l : Measurable
          (fun x ↦ ENNReal.ofReal (C_env * packetSpatialProfile d η (h n) (r n) x)) :=
        ENNReal.measurable_ofReal.comp (continuous_const.mul ha_cd.continuous).measurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hfin htop hmeas_l.aestronglyMeasurable,
        show xLpVInftyENorm p (packetDatum d η ψ (h n) (r n)) =
          eLpNorm (fun x ↦ eLpNorm (fun v ↦ packetDatum d η ψ (h n) (r n) (x, v)) ⊤ volume)
            (ENNReal.ofReal p) volume from rfl,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hfin htop haemeas_v.aestronglyMeasurable]
      have hlin :
          ∫⁻ x, ‖ENNReal.ofReal (C_env * packetSpatialProfile d η (h n) (r n) x)‖ₑ ^
            (ENNReal.ofReal p).toReal =
          ENNReal.ofReal C_env ^ (ENNReal.ofReal p).toReal *
            ∫⁻ x, ‖eLpNorm (fun v ↦ packetDatum d η ψ (h n) (r n) (x, v)) ⊤ volume‖ₑ ^
              (ENNReal.ofReal p).toReal := by
        have hrw : ∀ x,
            ‖ENNReal.ofReal (C_env * packetSpatialProfile d η (h n) (r n) x)‖ₑ ^
              (ENNReal.ofReal p).toReal =
            ENNReal.ofReal C_env ^ (ENNReal.ofReal p).toReal *
              ‖eLpNorm (fun v ↦ packetDatum d η ψ (h n) (r n) (x, v)) ⊤ volume‖ₑ ^
                (ENNReal.ofReal p).toReal := by
          intro x
          rw [eNorm_eq_self, hpt_eq x, Real.eNorm_eq_ofReal hC_pos.le,
            eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
        simp_rw [hrw]
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
          ENNReal.ofReal_ne_top)
      rw [hlin, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel
          (ENNReal.toReal_ne_zero.mpr ⟨hfin, htop⟩), ENNReal.rpow_one]
    rw [heLp_eq]
    have hXp_le := packetDatum_xLpVInftyNorm_le hp hη hψ (hh0 n) (hh1 n) (hr0 n) (hrh n)
    have hXp_fin : xLpVInftyENorm p (packetDatum d η ψ (h n) (r n)) ≠ ⊤ := by
      obtain ⟨hadm, h01_n, hsupp_n⟩ :=
        isAdmissibleDatum_packetDatum hη hψ (hh0 n) (hh1 n).le (hr0 n) (hrh n)
      exact (xLpVInftyNorm_le_measure_rpow_of_support hp hadm.1.continuous h01_n
        (isCompact_commonSpatialBox d).measurableSet
        (isCompact_commonSpatialBox d).measure_lt_top.ne
        fun x v hne ↦ (hsupp_n x v hne).1).1
    have hXp_enorm : xLpVInftyENorm p (packetDatum d η ψ (h n) (r n)) ≤
        ENNReal.ofReal (packetXpConst d ^ (1 / p) * (r n / h n) ^ ((d : ℝ) / p)) := by
      rw [← ENNReal.ofReal_toReal hXp_fin]
      exact ENNReal.ofReal_le_ofReal hXp_le
    calc
      ENNReal.ofReal C_env * xLpVInftyENorm p (packetDatum d η ψ (h n) (r n))
        ≤ ENNReal.ofReal C_env *
            ENNReal.ofReal (packetXpConst d ^ (1 / p) * (r n / h n) ^ ((d : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hXp_enorm bot_le
      _ = ENNReal.ofReal (C_env * packetXpConst d ^ (1 / p) * (r n / h n) ^ ((d : ℝ) / p)) := by
          rw [← ENNReal.ofReal_mul hC_pos.le, mul_assoc]
  have hG0_bound : ∀ n,
      (eLpNorm (nguyenEnvelopeZero m (packetDatum d η ψ (h n) (r n)))
        (ENNReal.ofReal p) volume).toReal ≤
      C_env * packetXpConst d ^ (1 / p) * (r n / h n) ^ ((d : ℝ) / p) := by
    intro n
    have hr_div_nonneg : 0 ≤ r n / h n := div_nonneg (hr0 n).le (hh0 n).le
    have hmono : eLpNorm (nguyenEnvelopeZero m (packetDatum d η ψ (h n) (r n)))
        (ENNReal.ofReal p) volume ≤
        eLpNorm (fun x ↦ ENNReal.ofReal (C_env * packetSpatialProfile d η (h n) (r n) x))
          (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono_eNorm ?_ fun x ↦ ?_
      · have hcd_all : Continuous (fun q : PhaseSpace d ↦
            japaneseBracket q.2 ^ m * |packetDatum d η ψ (h n) (r n) q|) := by
          have ha_cd : ContDiff ℝ ∞ (packetSpatialProfile d η (h n) (r n)) := by
            rw [packetSpatialProfile_def]
            refine ContDiff.sum fun z _ ↦ hη.1.comp (by fun_prop)
          have hjb_cont : Continuous (japaneseBracket (d := d)) :=
            (continuous_const.add (continuous_norm.pow 2)).sqrt
          have hdat_cont : Continuous (packetDatum d η ψ (h n) (r n)) :=
            (ha_cd.continuous.comp continuous_fst).mul (hψ.2.1.continuous.comp continuous_snd)
          exact ((hjb_cont.rpow_const (fun v ↦ Or.inl
            (by linarith [one_le_japaneseBracket v]))).comp continuous_snd).mul hdat_cont.abs
        exact hcd_all.aestronglyMeasurable.eLpNorm_prod_right
      · rw [eNorm_eq_self]
        exact (hG_pt (hh0 n) (hr0 n) (hrh n) hθ0 hθ1 x).1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans (ha_Lp n))).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hGθ_bound : ∀ n,
      (eLpNorm (nguyenEnvelopeHolder m θ (packetDatum d η ψ (h n) (r n)))
        (ENNReal.ofReal p) volume).toReal ≤
      C_env * packetXpConst d ^ (1 / p) * (r n / h n) ^ ((d : ℝ) / p) := by
    intro n
    have hr_div_nonneg : 0 ≤ r n / h n := div_nonneg (hr0 n).le (hh0 n).le
    have ha_cd : ContDiff ℝ ∞ (packetSpatialProfile d η (h n) (r n)) := by
      rw [packetSpatialProfile_def]
      refine ContDiff.sum fun z _ ↦ hη.1.comp (by fun_prop)
    have hjb_cont : Continuous (japaneseBracket (d := d)) :=
      (continuous_const.add (continuous_norm.pow 2)).sqrt
    have hdat_cont : Continuous (packetDatum d η ψ (h n) (r n)) :=
      (ha_cd.continuous.comp continuous_fst).mul (hψ.2.1.continuous.comp continuous_snd)
    let φ : EuclideanSpace ℝ (Fin d) → PhaseSpace d → ℝ := fun w q ↦
      japaneseBracket q.2 ^ m *
        (|packetDatum d η ψ (h n) (r n) (q.1, q.2 + w) -
          packetDatum d η ψ (h n) (r n) q| / ‖w‖ ^ θ)
    have hφ_cont : ∀ w : EuclideanSpace ℝ (Fin d), Continuous (φ w) := by
      intro w
      have hshift : Continuous (fun q : PhaseSpace d ↦
          packetDatum d η ψ (h n) (r n) (q.1, q.2 + w)) :=
        hdat_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
      exact ((hjb_cont.rpow_const (fun v ↦ Or.inl
        (by linarith [one_le_japaneseBracket v]))).comp continuous_snd).mul
        ((hshift.sub hdat_cont).abs.div_const _)
    let W : Set (EuclideanSpace ℝ (Fin d)) := {w | 0 < ‖w‖ ∧ ‖w‖ ≤ 1}
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense W
    have : Countable D := hD_count.to_subtype
    have hsup_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        nguyenEnvelopeHolder m θ (packetDatum d η ψ (h n) (r n)) x =
          ⨆ u : D, eLpNorm (fun v ↦ φ u.1 (x, v)) ⊤ volume := by
      intro x
      have hrew : nguyenEnvelopeHolder m θ (packetDatum d η ψ (h n) (r n)) x =
          ⨆ w : W, eLpNorm (fun v ↦ φ w.1 (x, v)) ⊤ volume := by
        dsimp [nguyenEnvelopeHolder, φ, W]
        rw [iSup_subtype']
        rfl
      rw [hrew]
      refine le_antisymm (iSup_le fun w ↦ ?_)
        (iSup_comp_le (fun w : W ↦ eLpNorm (fun v ↦ φ w.1 (x, v)) ⊤ volume)
          (Subtype.val : D → W))
      set a : ℝ≥0∞ := ⨆ u : D, eLpNorm (fun v ↦ φ u.1 (x, v)) ⊤ volume
      have hclosed : IsClosed {y : W | eLpNorm (fun v ↦ φ y.1 (x, v)) ⊤ volume ≤ a} := by
        rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro w₀ hw₀
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw₀
        have hw₀_pos : 0 < ‖w₀.1‖ := w₀.2.1
        have hfin2 : eLpNorm (fun v ↦ φ w₀.1 (x, v)) ⊤ volume ≠ ⊤ := by
          have hb := (hG_pt (hh0 n) (hr0 n) (hrh n) hθ0 hθ1 x).2
          have hle_sup : eLpNorm (fun v ↦ φ w₀.1 (x, v)) ⊤ volume ≤
              nguyenEnvelopeHolder m θ (packetDatum d η ψ (h n) (r n)) x := by
            dsimp [nguyenEnvelopeHolder, φ]
            exact le_iSup₂_of_le w₀.1 w₀.2 le_rfl
          exact ((hle_sup.trans hb).trans_lt ENNReal.ofReal_lt_top).ne
        have ha_fin : a ≠ ⊤ := ne_top_of_lt hw₀
        have hdiff_pos : 0 < (eLpNorm (fun v ↦ φ w₀.1 (x, v)) ⊤ volume).toReal - a.toReal :=
          sub_pos.mpr ((ENNReal.toReal_lt_toReal ha_fin hfin2).mpr hw₀)
        let ε' : ℝ := ((eLpNorm (fun v ↦ φ w₀.1 (x, v)) ⊤ volume).toReal - a.toReal) / 2
        have hε' : 0 < ε' := half_pos hdiff_pos
        let K : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
          closedBall 0 1 ×ˢ closedBall 0 (R + 2)
        have hK_comp : IsCompact K :=
          (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 (R + 2))
        have hjoint_cont : ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ φ p.1 (x, p.2))
            {p | ‖w₀.1‖ / 2 ≤ ‖p.1‖} := by
          have hjb_pow : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket v ^ m) :=
            hjb_cont.rpow_const fun v ↦ Or.inl (by linarith [one_le_japaneseBracket v])
          have hnum_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              |packetDatum d η ψ (h n) (r n) (x, p.2 + p.1) -
                packetDatum d η ψ (h n) (r n) (x, p.2)|) :=
            ((hdat_cont.comp (continuous_const.prodMk (continuous_snd.add continuous_fst))).sub
              (hdat_cont.comp (continuous_const.prodMk continuous_snd))).abs
          have hden_cont : ContinuousOn
              (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1‖ ^ θ)
              {p | ‖w₀.1‖ / 2 ≤ ‖p.1‖} :=
            (continuous_norm.comp continuous_fst).continuousOn.rpow_const fun p hp_mem ↦
              Or.inl (by
                have := hp_mem
                dsimp only [Set.mem_ofPred_eq, Function.comp_apply] at *
                linarith)
          exact (hjb_pow.comp continuous_snd).continuousOn.mul (hnum_cont.continuousOn.div hden_cont
            fun p hp_mem ↦ by
              have := hp_mem; dsimp at *
              exact (Real.rpow_pos_of_pos (by linarith) θ).ne')
        have hclosed_ann : IsClosed
            {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ‖w₀.1‖ / 2 ≤ ‖p.1‖} :=
          isClosed_le continuous_const (continuous_norm.comp continuous_fst)
        have huc : UniformContinuousOn
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ φ p.1 (x, p.2))
            (K ∩ {p | ‖w₀.1‖ / 2 ≤ ‖p.1‖}) :=
          (hK_comp.inter_right hclosed_ann).uniformContinuousOn_of_continuous
            (hjoint_cont.mono Set.inter_subset_right)
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
        refine ⟨min δ₀ (‖w₀.1‖ / 2), lt_min hδ₀_pos (half_pos hw₀_pos), fun w hw ↦ ?_⟩
        have hw_dist : dist w w₀ < min δ₀ (‖w₀.1‖ / 2) := Metric.mem_ball.mp hw
        have hw_half : ‖w₀.1‖ / 2 ≤ ‖w.1‖ := by
          have hsub : ‖w₀.1‖ - ‖w.1‖ ≤ ‖w₀.1 - w.1‖ := norm_sub_norm_le w₀.1 w.1
          have hd : dist w.1 w₀.1 < ‖w₀.1‖ / 2 :=
            lt_of_lt_of_le hw_dist (min_le_right _ _)
          rw [dist_eq_norm, norm_sub_rev] at hd
          linarith
        have hpt_diff : ∀ v : EuclideanSpace ℝ (Fin d),
            |φ w₀.1 (x, v) - φ w.1 (x, v)| ≤ ε' := by
          intro v
          rw [abs_sub_comm]
          by_cases hv : ‖v‖ ≤ R + 2
          · have hp1 : (w.1, v) ∈ K ∩ {p | ‖w₀.1‖ / 2 ≤ ‖p.1‖} :=
              ⟨⟨mem_closedBall_zero_iff.mpr w.2.2, mem_closedBall_zero_iff.mpr hv⟩, hw_half⟩
            have hp0 : (w₀.1, v) ∈ K ∩ {p | ‖w₀.1‖ / 2 ≤ ‖p.1‖} :=
              ⟨⟨mem_closedBall_zero_iff.mpr w₀.2.2, mem_closedBall_zero_iff.mpr hv⟩,
                by dsimp; linarith⟩
            have hdist_p : dist (w.1, v) (w₀.1, v) < δ₀ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact lt_of_lt_of_le hw_dist (min_le_left _ _)
            exact (hδ₀ (w.1, v) hp1 (w₀.1, v) hp0 hdist_p).le
          · push Not at hv
            have hsupp_v := (isAdmissibleDatum_packetDatum hη hψ (hh0 n) (hh1 n).le
              (hr0 n) (hrh n)).2.2
            have hz1 : packetDatum d η ψ (h n) (r n) (x, v) = 0 := by
              by_contra hne; linarith [(hsupp_v x v hne).2]
            have hz2 : packetDatum d η ψ (h n) (r n) (x, v + w.1) = 0 := by
              by_contra hne
              have hlt := (hsupp_v x (v + w.1) hne).2
              have htri : ‖v‖ ≤ ‖v + w.1‖ + ‖w.1‖ := by
                calc
                  ‖v‖ = ‖(v + w.1) - w.1‖ := by congr 1; abel
                  _ ≤ ‖v + w.1‖ + ‖w.1‖ := norm_sub_le _ _
              linarith [w.2.2]
            have hz3 : packetDatum d η ψ (h n) (r n) (x, v + w₀.1) = 0 := by
              by_contra hne
              have hlt := (hsupp_v x (v + w₀.1) hne).2
              have htri : ‖v‖ ≤ ‖v + w₀.1‖ + ‖w₀.1‖ := by
                calc
                  ‖v‖ = ‖(v + w₀.1) - w₀.1‖ := by congr 1; abel
                  _ ≤ ‖v + w₀.1‖ + ‖w₀.1‖ := norm_sub_le _ _
              linarith [w₀.2.2]
            simp [φ, hz1, hz2, hz3, hε'.le]
        have htri : ∀ v, ‖φ w₀.1 (x, v)‖ₑ ≤ ‖φ w.1 (x, v)‖ₑ + ENNReal.ofReal ε' := by
          intro v
          have h1 : ‖φ w₀.1 (x, v)‖ ≤ ‖φ w.1 (x, v)‖ + ε' := by
            calc
              ‖φ w₀.1 (x, v)‖ = ‖(φ w₀.1 (x, v) - φ w.1 (x, v)) + φ w.1 (x, v)‖ := by
                congr 1; abel
              _ ≤ ‖φ w₀.1 (x, v) - φ w.1 (x, v)‖ + ‖φ w.1 (x, v)‖ := norm_add_le _ _
              _ ≤ ε' + ‖φ w.1 (x, v)‖ := by
                rw [Real.norm_eq_abs]; gcongr; exact hpt_diff v
              _ = ‖φ w.1 (x, v)‖ + ε' := add_comm _ _
          calc
            ‖φ w₀.1 (x, v)‖ₑ ≤ ENNReal.ofReal (‖φ w.1 (x, v)‖ + ε') := by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal h1
            _ = ‖φ w.1 (x, v)‖ₑ + ENNReal.ofReal ε' := by
              rw [ENNReal.ofReal_add (norm_nonneg _) hε'.le, ofReal_norm]
        have h21 : eLpNorm (fun v ↦ φ w₀.1 (x, v)) ⊤ volume ≤
            eLpNorm (fun v ↦ φ w.1 (x, v)) ⊤ volume + ENNReal.ofReal ε' := by
          calc
            eLpNorm (fun v ↦ φ w₀.1 (x, v)) ⊤ volume
              ≤ eLpNorm (fun v ↦ ‖φ w.1 (x, v)‖ₑ.toReal + ε') ⊤ volume := by
                refine eLpNorm_mono_eNorm
                  ((hφ_cont w₀.1).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                  fun v ↦ ?_
                have hpos_r : 0 ≤ ‖φ w.1 (x, v)‖ₑ.toReal + ε' := by positivity
                rw [Real.eNorm_eq_ofReal hpos_r,
                  ENNReal.ofReal_add ENNReal.toReal_nonneg hε'.le,
                  ENNReal.ofReal_toReal eNorm_ne_top]
                exact htri v
            _ ≤ eLpNorm (fun v ↦ φ w.1 (x, v)) ⊤ volume + ENNReal.ofReal ε' := by
                have hconst_le :
                    eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ ε') ⊤ volume ≤
                      ENNReal.ofReal ε' := by
                  rw [eLpNorm_exponent_top aestronglyMeasurable_const]
                  exact eLpNormEssSup_le_of_ae_bound (C := ε')
                    (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun _ ↦
                      by rw [Real.norm_of_nonneg hε'.le])
                have hsum_eq : (fun v ↦ ‖φ w.1 (x, v)‖ₑ.toReal + ε') =
                    (fun v ↦ ‖φ w.1 (x, v)‖ₑ.toReal) + (fun _ ↦ ε') := rfl
                have hfun_norm : (fun v ↦ ‖φ w.1 (x, v)‖ₑ.toReal) =
                    fun v ↦ ‖φ w.1 (x, v)‖ := by
                  ext v
                  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
                have hmeas_phi : AEStronglyMeasurable (fun v ↦ φ w.1 (x, v)) volume :=
                  ((hφ_cont w.1).comp
                    (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                have hmeas_norm : AEStronglyMeasurable (fun v ↦ ‖φ w.1 (x, v)‖) volume :=
                  hmeas_phi.norm
                have hmeas_const :
                    AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ε') volume :=
                  aestronglyMeasurable_const
                rw [hsum_eq, hfun_norm]
                have hadd : eLpNorm ((fun v ↦ ‖φ w.1 (x, v)‖) + (fun _ ↦ ε')) ⊤ volume ≤
                    eLpNorm (fun v ↦ ‖φ w.1 (x, v)‖) ⊤ volume +
                      eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ ε') ⊤ volume := by
                  refine eLpNorm_add_le le_top
                refine hadd.trans ?_
                rw [eLpNorm_norm]
                · gcongr
                · exact hmeas_phi
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        by_contra hle_a
        push Not at hle_a
        have hle_sum : eLpNorm (fun v ↦ φ w₀.1 (x, v)) ⊤ volume ≤ a + ENNReal.ofReal ε' :=
          h21.trans (add_le_add_left hle_a _)
        have hle_real := (ENNReal.toReal_le_toReal hfin2
          (ENNReal.add_ne_top.mpr ⟨ha_fin, ENNReal.ofReal_ne_top⟩)).mpr hle_sum
        rw [ENNReal.toReal_add ha_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε'.le]
          at hle_real
        dsimp [ε'] at hle_real
        linarith
      have hsub_dense : Set.range (Subtype.val : D → W) ⊆
          {y : W | eLpNorm (fun v ↦ φ y.1 (x, v)) ⊤ volume ≤ a} := by
        rintro _ ⟨u, rfl⟩
        exact le_iSup (fun u : D ↦ eLpNorm (fun v ↦ φ u.1 (x, v)) ⊤ volume) u
      have hcl_sub := closure_minimal hsub_dense hclosed
      rw [hD_dense.denseRange_val.closure_range] at hcl_sub
      exact hcl_sub (Set.mem_univ w)
    have haemeas_sup :
        AEMeasurable (nguyenEnvelopeHolder m θ (packetDatum d η ψ (h n) (r n))) volume := by
      have heq_fun : nguyenEnvelopeHolder m θ (packetDatum d η ψ (h n) (r n)) =
          fun x ↦ ⨆ u : D, eLpNorm (fun v ↦ φ u.1 (x, v)) ⊤ volume := funext hsup_eq
      rw [heq_fun]
      exact AEMeasurable.iSup fun u : D ↦
        (hφ_cont u.1).aestronglyMeasurable.eLpNorm_prod_right.aemeasurable
    have hmono : eLpNorm (nguyenEnvelopeHolder m θ (packetDatum d η ψ (h n) (r n)))
        (ENNReal.ofReal p) volume ≤
        eLpNorm (fun x ↦ ENNReal.ofReal (C_env * packetSpatialProfile d η (h n) (r n) x))
          (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono_eNorm haemeas_sup.aestronglyMeasurable fun x ↦ ?_
      rw [eNorm_eq_self]
      exact (hG_pt (hh0 n) (hr0 n) (hrh n) hθ0 hθ1 x).2
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans (ha_Lp n))).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hd_ne : d ≠ 0 := by omega
  have hdp_pos : 0 < (d : ℝ) / p := by positivity
  have hL1_lim :
      Tendsto (fun n ↦ ∫ q : PhaseSpace d, packetDatum d η ψ (h n) (r n) q) atTop (𝓝 0) := by
    have h_upper : Tendsto
        (fun n ↦ packetMassConst d ψ * (r n / h n) ^ d) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n ↦ (r n / h n) ^ d) atTop (𝓝 0) := by
        simpa [zero_pow hd_ne] using hratio.pow d
      simpa using hpow.const_mul (packetMassConst d ψ)
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) h_upper
    · exact integral_nonneg fun q ↦
        (isAdmissibleDatum_packetDatum hη hψ (hh0 n) (hh1 n).le (hr0 n) (hrh n)).2.1 q |>.1
    · exact packetDatum_integral_le hη hψ (hh0 n) (hh1 n) (hr0 n) (hrh n)
  have h_env_upper : Tendsto
      (fun n ↦ C_env * packetXpConst d ^ (1 / p) * (r n / h n) ^ ((d : ℝ) / p)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n ↦ (r n / h n) ^ ((d : ℝ) / p)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hdp_pos.ne'] using hratio.rpow_const (Or.inr hdp_pos.le)
    simpa using hrpow.const_mul (C_env * packetXpConst d ^ (1 / p))
  have hG0_lim : Tendsto
      (fun n ↦ (eLpNorm (nguyenEnvelopeZero m (packetDatum d η ψ (h n) (r n)))
        (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hG0_bound h_env_upper
  have hGθ_lim : Tendsto
      (fun n ↦ (eLpNorm (nguyenEnvelopeHolder m θ (packetDatum d η ψ (h n) (r n)))
        (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hGθ_bound h_env_upper
  simpa using (hL1_lim.add hG0_lim).add hGθ_lim

/-- **Uniform upper bound on output $X_p$ norms** (Section 3.3): under the hypotheses of
Proposition 3, $\|f^{h,r}(h)\|_{X_p} \le (3 + 2r + 2(R + 1)h)^{d/p}$ for all $1 \le p < \infty$. -/
theorem packet_solution_xLpVInftyNorm_le {d : ℕ} (hd : 1 ≤ d) {σ R p : ℝ}
    (hσ : |σ| ≤ 1) (hp : 1 ≤ p)
    {η ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSpatialCutoff η) (hψ : IsVelocityCutoff R ψ)
    {h r : ℝ} (hh0 : 0 < h) (hh_star : h < packetMaxSpacing d R ψ)
    (hr0 : 0 < r) (hr_star : r < min (h / 4) (packetMaxRadius d R ψ))
    {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsVlasovPoissonClassicalSol d σ (packetDatum d η ψ h r) f) :
    xLpVInftyNorm p (f h) ≤ (3 + 2 * r + 2 * (R + 1) * h) ^ ((d : ℝ) / p) := by
  have hR : 0 < R := lt_trans (by positivity) hψ.1
  have hp0 : 0 < p := by linarith
  have hh1 : h < 1 := lt_of_lt_of_le hh_star (packetMaxSpacing_le_one ψ)
  have hrh : r < h / 4 := lt_of_lt_of_le hr_star (min_le_left _ _)
  have hr_rad : r < packetMaxRadius d R ψ := lt_of_lt_of_le hr_star (min_le_right _ _)
  obtain ⟨_, h01, hsupp⟩ := isAdmissibleDatum_packetDatum hη hψ hh0 hh1.le hr0 hrh
  set C₀ : ℝ := charFieldConst d R
  set c₀ : ℝ := charSmallnessConst d R
  set C₁ : ℝ := packetMassConst d ψ ^ ((1 : ℝ) / d)
  have hC₀ : 0 < C₀ := charFieldConst_pos d hR
  have hc₀ : 0 < c₀ := charSmallnessConst_pos d hR
  have hM_pos : 0 < packetMassConst d ψ := packetMassConst_pos d ψ
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos hM_pos _
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hM_nonneg : 0 ≤ ∫ q : PhaseSpace d, packetDatum d η ψ h r q :=
    integral_nonneg fun q ↦ (h01 q).1
  have hM_le : ∫ q : PhaseSpace d, packetDatum d η ψ h r q ≤
      packetMassConst d ψ * (r / h) ^ d :=
    packetDatum_integral_le hη hψ hh0 hh1 hr0 hrh
  have hM_root : (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d) ≤
      C₁ * (r / h) := by
    calc
      (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d)
        ≤ (packetMassConst d ψ * (r / h) ^ d) ^ ((1 : ℝ) / d) :=
          Real.rpow_le_rpow hM_nonneg hM_le (by positivity)
      _ = C₁ * ((r / h) ^ d) ^ ((1 : ℝ) / d) :=
          Real.mul_rpow hM_pos.le (by positivity)
      _ = C₁ * (r / h) := by
          rw [← Real.rpow_natCast (r / h) d, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hr_bound₁ : r < c₀ / (2 * C₁) :=
    lt_of_lt_of_le hr_rad (min_le_left _ _)
  have hC₁r : C₁ * r < c₀ / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * C₁)).mp hr_bound₁
    linarith
  have hsmall : h * (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d) ≤ c₀ := by
    calc
      h * (∫ q : PhaseSpace d, packetDatum d η ψ h r q) ^ ((1 : ℝ) / d)
        ≤ h * (C₁ * (r / h)) := mul_le_mul_of_nonneg_left hM_root hh0.le
      _ = C₁ * r := by field_simp [hh0.ne']
      _ ≤ c₀ := by linarith
  obtain ⟨hvel_supp, _, _⟩ :=
    characteristics_estimates hd hσ hh0 hR hf h01 (fun x v hne ↦ (hsupp x v hne).2) hsmall
  let a : ℝ := -1 - r - (R + 1) * h
  let b : ℝ := 2 + r + (R + 1) * h
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Set.Icc a b}
  have hab : a ≤ b := by dsimp [a, b]; nlinarith [hh0, hr0, hR]
  have hba : b - a = 3 + 2 * r + 2 * (R + 1) * h := by dsimp [a, b]; ring
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Icc a b} := by
      ext x; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
  have hS_vol : volume S = ENNReal.ofReal ((3 + 2 * r + 2 * (R + 1) * h) ^ d) := by
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.pi univ fun _ : Fin d ↦ Set.Icc a b) = S := by
      ext x
      dsimp [S]
      constructor
      · intro hx i
        exact hx i (Set.mem_univ i)
      · intro hx i _
        exact hx i
    rw [← hpre,
      hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
      Measure.pi_pi]
    simp [Real.volume_Icc, hba,
      ← ENNReal.ofReal_pow (by linarith [hab, hba] : 0 ≤ 3 + 2 * r + 2 * (R + 1) * h)]
  have hS_fin : volume S ≠ ⊤ := by rw [hS_vol]; exact ENNReal.ofReal_ne_top
  have hcont_fh : Continuous (f h) := hf.2.1.comp (continuous_const.prodMk continuous_id)
  have hf' := hf
  obtain ⟨_, _, _, X, V, _, _, _, hXt, _, hdX, _, htrans, hinv, _, _, _, _, _, _⟩ := hf'
  have hsupp_S : ∀ x v, f h (x, v) ≠ 0 → x ∈ S := by
    intro x v hne
    rw [htrans h hh0.le x v, packetDatum_apply] at hne
    have ha_ne : packetSpatialProfile d η h r (X 0 h x v) ≠ 0 := left_ne_zero_of_mul hne
    have hex_z : ∃ z ∈ gridLattice d h, ‖X 0 h x v - z‖ < r := by
      by_contra hno
      push Not at hno
      apply ha_ne
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      by_contra hnz
      have hlt := hη.2.2.2.2 _ hnz
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_mul_lt_iff₀ hr0,
        mul_one] at hlt
      linarith [hno z hz]
    obtain ⟨z, hz_grid, hXz⟩ := hex_z
    obtain ⟨k, hk, rfl⟩ := (mem_gridLattice_iff hh0).mp hz_grid
    have hV_lip : ∀ s ∈ Set.Icc 0 h, ‖V s h x v‖ ≤ R + 1 := by
      intro s hs
      have hfs_ne : f s (X s h x v, V s h x v) ≠ 0 := by
        rw [hinv h hh0.le x v s hs, packetDatum_apply]
        exact hne
      exact (hvel_supp s hs _ _ hfs_ne).le
    have hX_shift : ‖x - X 0 h x v‖ ≤ (R + 1) * h := by
      have hdiff := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hdX h x v s hs).hasDerivWithinAt) hV_lip ⟨le_rfl, hh0.le⟩ ⟨hh0.le, le_rfl⟩
      rw [hXt h x v, sub_zero, Real.norm_of_nonneg hh0.le] at hdiff
      exact hdiff
    intro i
    have hcoord_X : |X 0 h x v i - h * (k i : ℝ)| ≤ r :=
      (PiLp.norm_apply_le (X 0 h x v - gridPoint h k) i).trans hXz.le
    have hcoord_x : |x i - X 0 h x v i| ≤ (R + 1) * h :=
      (PiLp.norm_apply_le (x - X 0 h x v) i).trans hX_shift
    have h1 := abs_le.mp hcoord_X
    have h2 := abs_le.mp hcoord_x
    have h3 := hk i
    change a ≤ x i ∧ x i ≤ b
    dsimp [a, b]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hbound := (xLpVInftyNorm_le_measure_rpow_of_support hp hcont_fh
    (fun z ↦ range_Icc_of_classicalSol hf h01 hh0.le z) hS_meas hS_fin hsupp_S).2
  refine hbound.trans_eq ?_
  dsimp [Measure.real]
  rw [hS_vol, ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_natCast (3 + 2 * r + 2 * (R + 1) * h) d,
    ← Real.rpow_mul (by positivity),
    show (d : ℝ) * (1 / p) = (d : ℝ) / p by ring]

end EndpointsAndComparison

end Papers.arxiv_2609_20682
